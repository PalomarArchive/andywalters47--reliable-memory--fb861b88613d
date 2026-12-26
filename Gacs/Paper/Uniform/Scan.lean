module

public import Gacs.Paper.Uniform.Cost

/-! I → Nine.computes. The passes charged for Theorem 9.2 use one
scanner on §9.1's Work track. A pass moves one site per update,
reflecting at a delimiter. This is the local cellular implementation.
No rule evaluation or unbounded register is available at a site. -/

@[expose] public section

namespace Gacs.Paper.Uniform

open Nine
open Strong (Word)
variable {σ γ α : Type}

/-- A fixed finite-state code for the scanner and work register. -/
structure Store (α : Type) where
  width : ℕ
  put : α → Word width
  get : Word width → α
  back : ∀ a, get (put a) = a

/-- A fixed enumeration of the work alphabet suffices. The width
is independent of the level, input, strip length and run time. -/
def dictionary [DecidableEq α] (xs : List α) (a : α) (h : ∀ x, x ∈ xs) : Store α where
  width := Nat.clog 2 xs.length
  put z i := (xs.idxOf z).testBit i.val
  get w := xs[Nat.ofBits w]?.getD a
  back z := by
    have b := List.idxOf_lt_length_of_mem (h z)
    rw [Nat.ofBits_testBit,Nat.mod_eq_of_lt (b.trans_le (Nat.le_pow_clog (by decide) _)),
      List.getElem?_eq_getElem b,List.getElem_idxOf]
    rfl

structure Visit (σ γ : Type) where
  next : σ
  work : γ
  answer : Letter

/-- Direction false reads from left to right, true from right to
left. Only the finite state travels between sites. -/
structure Scan (σ γ : Type) where
  start : σ
  blank : γ
  visit : Bool → σ → Letter → γ → Visit σ γ
  turn : Bool → σ → σ
  store : Store (γ × Option (Bool × σ))

namespace Scan
variable (g : Scan σ γ)

abbrev Work := Tape (g.store.width+1)

def encode (i o : Letter) (a : γ) (h : Option (Bool × σ)) : g.Work :=
  Fin.cons i (Fin.cons o (Fin.cons .one
    (fun j => binaryLetter (g.store.put (a,h) j))))

def data (w : g.Work) : γ × Option (Bool × σ) :=
  g.store.get (fun j => decide (w j.succ.succ.succ = .one))

@[simp] theorem input_encode (i o : Letter) (a : γ) (h : Option (Bool × σ)) :
    g.encode i o a h 0 = i := by simp [encode]

@[simp] theorem output_encode (i o : Letter) (a : γ) (h : Option (Bool × σ)) :
    g.encode i o a h 1 = o := by
  change g.encode i o a h (Fin.succ 0) = _
  simp [encode]

@[simp] theorem mark_encode (i o : Letter) (a : γ) (h : Option (Bool × σ)) :
    g.encode i o a h 2 = .one := by
  change g.encode i o a h (Fin.succ (Fin.succ 0)) = _
  simp only [encode,Fin.cons_succ,Fin.cons_zero]

@[simp] theorem data_encode (i o : Letter) (a : γ) (h : Option (Bool × σ)) :
    g.data (g.encode i o a h) = (a,h) := by
  unfold data
  refine Eq.trans ?_ (g.store.back _)
  apply congrArg g.store.get
  funext j
  simp only [encode,Fin.cons_succ]
  cases g.store.put (a,h) j <;> decide

/-- The sender and receiver both see the old head state. The
outgoing state is computed from the sender's own input and work. -/
def signal (w : g.Work) (d : Bool) : Option (Bool × σ) :=
  if w 0 = .delimiter then none else
  match (g.data w).2 with
  | none => none
  | some (e,z) => if e = d then some (e,(g.visit e z (w 0) (g.data w).1).next) else none

def keep (o b : Letter) := if o = .star then b else o

def update (l c r : g.Work) : g.Work :=
  match (g.data c).2 with
  | none => g.encode (c 0) (c 1) (g.data c).1 ((g.signal l false).or (g.signal r true))
  | some (d,z) =>
    let t := g.visit d z (c 0) (g.data c).1
    let h := if (if d then l else r) 0 = .delimiter then some (!d,g.turn d t.next) else none
    g.encode (c 0) (keep (c 1) t.answer) t.work h

/-- At initialization the left wall launches the scanner, and
only at initialization. Walls and the all-star row are fixed. -/
def localRule : Transition g.Work := fun (l,c,r) =>
  if c 0 = .delimiter ∨ c 2 = .star then c
  else if c 2 = .zero then
    g.encode (c 0) (c 1) g.blank (if l 0 = .delimiter then some (false,g.start) else none)
  else g.update l c r

/-- The scanner is a standard computer on the actual four-letter
alphabet, including off-trajectory neighborhoods. -/
theorem lawful : Standard g.localRule Input Output := by
  constructor
  · intro l c r
    funext i
    change g.localRule (l,c,r) 0 = c 0
    simp only [localRule,update]
    split_ifs <;> try rfl
    rcases e : (g.data c).2 with _|⟨d,z⟩ <;> simp
  · apply (monotone_iff _ _).mpr
    intro l c r i h
    change c 1 ≠ .star at h
    change g.localRule (l,c,r) 1 = c 1
    simp only [localRule,update]
    split_ifs <;> try rfl
    rcases e : (g.data c).2 with _|⟨d,z⟩ <;> simp [keep,h]
  · intro l c r h
    exact ite_eq_left (Or.inl (h 0))
  · intro a
    exact ite_eq_left (Or.inr rfl)

def machine : Computer := ⟨g.store.width+1,g.localRule,g.lawful⟩

end Scan
end Gacs.Paper.Uniform
