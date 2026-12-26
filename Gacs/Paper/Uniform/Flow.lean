module

public import Gacs.Paper.Uniform.Register

/-! I → §9.2. Finite control for the passes of the interpreter.
Sequencing, tests and loops use disjoint finite program locations.
An exit returns just one bit to its continuation. -/

@[expose] public section

namespace Gacs.Paper.Uniform

open Nine
variable {γ : Type}

/-- Program positions are fixed and finite. No register holds a
word wider than the initialized strip. An inr target exits. -/
structure Flow (γ : Type) where
  Pc : Type
  small : Finite Pc
  start : Pc
  op : Pc → Op γ
  edge : Pc → Bool → Pc ⊕ Bool

namespace Flow
attribute [instance] small

variable {m : ℕ} {p : Bits} {w u v : ℕ → γ} {n k : ℕ} {flag : Bool}

abbrev End (f : Flow γ) := f.Pc ⊕ Bool

/-- Exactly n instructions from one position to another on the
same scalar input. Answers are released only after exit. -/
inductive Path (f : Flow γ) (m : ℕ) (p : Bits) :
    End f → (ℕ → γ) → ℕ → End f → (ℕ → γ) → Prop where
  | stay (q a) : Path f m p q a 0 q a
  | step {q a b c x n e} :
      streams m p (f.op q) a b (fun _ => .star) c →
      Path f m p (f.edge q c) b n e x →
      Path f m p (.inl q) a (n+1) e x

def runs (f : Flow γ) (m : ℕ) (p : Bits) (w : ℕ → γ) (n : ℕ) (v : ℕ → γ) (b : Bool) :=
  f.Path m p (.inl f.start) w n (.inr b) v

variable {f g : Flow γ}

/-- Consecutive fragments have additive instruction counts. -/
theorem Path.chain {a b c : End f} (h : f.Path m p a w n b u) (l : f.Path m p b u k c v) :
    f.Path m p a w (n+k) c v := by
  induction h with
  | stay => simpa using l
  | step e _ ih =>
    rw [Nat.succ_add]
    exact .step e (ih l)

/-- Renaming positions and redirecting the two exits preserves
each pass of a fragment, without copying its input. -/
theorem Path.lift {a b : End f} (h : f.Path m p a w n b u)
    (loc : f.Pc → g.Pc) (out : Bool → End g) (o : ∀ x, g.op (loc x) = f.op x)
    (e : ∀ x b, g.edge (loc x) b = Sum.elim (Sum.inl ∘ loc) out (f.edge x b)) :
    g.Path m p (Sum.elim (Sum.inl ∘ loc) out a) w n (Sum.elim (Sum.inl ∘ loc) out b) u := by
  induction h with
  | stay => exact .stay _ _
  | @step q a b c x n l k _ ih =>
    change g.Path _ _ (.inl (loc q)) _ _ _ _
    exact .step (c := c) ((o q).symm ▸ k) ((e q c).symm ▸ ih)

def single (d : Op γ) : Flow γ :=
  ⟨Unit,inferInstance,(),fun _ => d,fun _ => Sum.inr⟩

theorem atom {d : Op γ} (h : streams m p d w u (fun _ => .star) flag) :
    (single d).runs m p w 1 u flag :=
  .step h (.stay _ _)

/-- Use the final carry bit to select the second program's
initial state. The underlying two position sets remain disjoint. -/
def follow (f g : Flow γ) (entry : Bool → g.Pc) : Flow γ where
  Pc := f.Pc ⊕ g.Pc
  small := inferInstance
  start := .inl f.start
  op := Sum.elim f.op g.op
  edge := Sum.elim
    (fun a b => Sum.elim (fun j => .inl (.inl j)) (fun x => .inl (.inr (entry x))) (f.edge a b))
    (fun a b => Sum.elim (fun j => .inl (.inr j)) Sum.inr (g.edge a b))

def thenDo (f g : Flow γ) := follow f g (fun _ => g.start)

theorem runs.thenDo (h : f.runs m p w n u flag) {b : Bool} (l : g.runs m p u k v b) :
    (f.thenDo g).runs m p w (n+k) v b := by
  have x := Path.lift (g := f.thenDo g) h Sum.inl (fun _ => .inl (.inr g.start))
    (fun _ => rfl) (fun _ _ => rfl)
  have y := Path.lift (g := f.thenDo g) l Sum.inr Sum.inr (fun _ => rfl) (fun _ _ => rfl)
  exact x.chain y

/-- Iterating a body does not change the fixed program or
serialize its instructions once per traversal. -/
def repeatWhile (f : Flow γ) : Flow γ where
  Pc := f.Pc
  small := f.small
  start := f.start
  op := f.op
  edge x b := Sum.elim Sum.inl (fun t => if t then .inl f.start else .inr false) (f.edge x b)

theorem runs.last (h : f.runs m p w n u false) :
    f.repeatWhile.runs m p w n u false :=
  Path.lift (g := f.repeatWhile) h id (fun b => if b then .inl f.start else .inr false)
    (fun _ => rfl) (fun _ _ => rfl)

theorem runs.more (h : f.runs m p w n u true)
    (l : f.repeatWhile.runs m p u k v false) :
    f.repeatWhile.runs m p w (n+k) v false := by
  have x := Path.lift (g := f.repeatWhile) h id (fun b => if b then .inl f.start else .inr false)
    (fun _ => rfl) (fun _ _ => rfl)
  exact x.chain l

end Flow
end Gacs.Paper.Uniform
