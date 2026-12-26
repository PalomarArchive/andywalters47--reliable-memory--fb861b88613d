module

public import Gacs.Paper.Uniform.Formula

/-! I → §9.9. The interpreter has a *fixed* bank of scratch
bit columns, independent of the serialized rule and the level.
The statically computed simultaneous depth may not exceed that
bound. A temporary itself may occupy the full length of Work. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Reader
open Nine Process
noncomputable section

abbrev cells := 256

structure Temps where
  vals : List ℕ

abbrev Row := Fin cells → Bool

instance : Layout Temps where
  Cell := Row
  small := inferInstance
  blank _ := false
  read v i j := (v.vals[j.val]?.getD 0).testBit i

variable {m u : ℕ} {p : Bits}

def saveTop (n : ℕ) (x : Bool) (s : Row) : Row := fun j =>
  if j.val = 0 then x else
  if h : n+(j.val-1) < cells then s ⟨_,h⟩ else false

theorem saveTop_digit (s : List ℕ) (x n : ℕ) (e : s.length ≤ cells) (i : ℕ) :
    saveTop n (x.testBit i) (digit (Temps.mk s) i) =
      digit (Temps.mk (x::s.drop n)) i := by
  funext j
  change (if j.val = 0 then _ else if _ : n+(j.val-1) < cells then
    (s[n+(j.val-1)]?.getD 0).testBit i else false) =
    ((x::s.drop n)[j.val]?.getD 0).testBit i
  cases k : j.val with
  | zero => simp
  | succ j =>
    simp only [Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,List.getElem?_cons_succ,
      List.getElem?_drop]
    split
    · rfl
    rename_i h
    rw [List.getElem?_eq_none (by omega)]
    exact (Nat.zero_testBit i).symm

def addTop : Process (ℕ × Temps) Temps := wire (fun z => saveTop 0 z.1 z.2)

theorem added (s : List ℕ) (x : ℕ) (e : s.length ≤ cells) :
    addTop.Run m p (x,⟨s⟩) 1 ⟨x::s⟩ false :=
  wires _ _ (saveTop_digit s x 0 e)

def binaryStep : Process (ℕ × Temps) Temps :=
  let inp : Process (ℕ × Temps) ℕ :=
    combinator.fromPort (fun z : Bool × Row => (z.1,z.2 0,z.2 1,false))
  inp.save.port (fun z => saveTop 2 z.1 z.2.2)

theorem binaryStep_run (s : List ℕ) (i x y : ℕ) (e : (x::y::s).length ≤ cells)
    (hi : i ≤ 8) (hf : i < 2^m) (hx : x < 2^u) (hy : y < 2^u) (hu : 2*u+1 ≤ m) :
    binaryStep.Run m p (i,⟨x::y::s⟩) (24*m+77)
      ⟨Nine.arithmetic x y i::s⟩ false := by
  have d := (combinator_run (p := p) i x y 0 hi hf hx hy hu).fromPort
    (A := ℕ × Temps) (fun z : Bool × Row => (z.1,z.2 0,z.2 1,false))
    (x := (i,⟨x::y::s⟩)) (by
      intro j
      change (_,_,_,false) = (_,_,_,Nat.testBit 0 j)
      rw [Nat.zero_testBit]; rfl)
  exact d.save.port _ (saveTop_digit _ _ 2 e)

def chooseStep : Process Temps Temps :=
  let test : Process Temps Temps := (less.fromPort (A := Temps) (fun z : Row => (false,z 0))).save.port Prod.snd
  test.branch (wire (fun s : Row => saveTop 3 (s 1) s)) (wire (fun s : Row => saveTop 3 (s 2) s))

theorem chooseStep_run (s : List ℕ) (c a b : ℕ) (e : (c::a::b::s).length ≤ cells)
    (hc : c < 2^m) :
    chooseStep.Run m p ⟨c::a::b::s⟩ 3 ⟨(if c = 0 then b else a)::s⟩ false := by
  have h := (less_run (p := p) 0 c (by positivity) hc).fromPort
    (A := Temps) (fun s : Row => (false,s 0))
    (x := ⟨c::a::b::s⟩) (by
      intro j
      change (false,_) = (Nat.testBit 0 j,_)
      rw [Nat.zero_testBit]; rfl)
  have v := h.save.port (C := Temps) Prod.snd (z := ⟨c::a::b::s⟩) (fun _ => rfl)
  by_cases t : c = 0
  · rw [decide_eq_false (by omega : ¬ 0 < c)] at v
    rw [ite_eq_left t]
    exact v.no (wires _ _ (saveTop_digit _ b 3 e)) _
  rw [decide_eq_true (by omega : 0 < c)] at v
  rw [ite_eq_right t]
  exact v.yes (wires _ _ (saveTop_digit _ a 3 e)) _

end
end Gacs.Paper.Uniform.Reader
