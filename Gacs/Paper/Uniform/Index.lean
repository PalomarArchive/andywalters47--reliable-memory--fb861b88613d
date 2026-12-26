module

public import Gacs.Paper.Uniform.Sweep

/-! I → finite traversal interpreter for 9.2. Relate physical
strip position 1+i to logical bit i. Either scan direction may
be used for a carry chain. A carry crosses exactly one position
at each update, irrespective of the contents of other tracks. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Scan
open Nine
variable {σ γ : Type} (g : Scan σ γ)

/-- m is the whole available interior including all padding. -/
def bitPos (m : ℕ) (back : Bool) (k : ℕ) := if back then m-1-k else k

variable {m k i : ℕ} {back : Bool}

theorem bitPos_lt (hk : k < m) : bitPos m back k < m := by
  unfold bitPos; split <;> omega

theorem reverse (hk : k < m) : bitPos m back (bitPos m back k) = k := by
  unfold bitPos; split <;> omega

theorem position (hk : k < m) : site (m+1) back k = (bitPos m back k:ℤ) + 1 := by
  unfold bitPos site; split <;> omega

/-- A page represents a vector of local work and output letters in
increasing physical order. No assumption is made beyond the walls. -/
def represents (m : ℕ) (a : Page γ) (w : ℕ → γ) (o : ℕ → Letter) :=
  ∀ i < m, a.work ((i:ℤ)+1) = w i ∧ a.out ((i:ℤ)+1) = o i

variable {a : Page γ} {w w' : ℕ → γ} {o b : ℕ → Letter}
    {state : ℕ → σ} {p : Bits}

/-- Exact computation of the contents of one physical pass,
given just the local equations on each register column. -/
theorem columns (h : represents m a w o)
    (t : ∀ j < m, let i := bitPos m back j
      g.visit back (state j) (sourceAt p ((i:ℤ)+1)) (w i) =
        ⟨state (j+1),w' i,b i⟩) :
    g.finish p (m+1) back (state 0) a = g.turn back (state m) ∧
    represents m (g.pass p (m+1) back (state 0) a) w'
      (fun i => keep (o i) (b i)) := by
  have carry_at (j : ℕ) (l : j ≤ m) :
      g.carry p (m+1) back (state 0) a j = state j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [carry,ih (by omega),position l,(h _ (bitPos_lt l)).1]
      exact congrArg Visit.next (t j l)
  constructor
  · rw [finish,Nat.add_sub_cancel,carry_at m le_rfl]
  intro i e
  let j := bitPos m back i
  have f : j < m := bitPos_lt e
  have eq : bitPos m back j = i := reverse e
  have pos := (position (back := back) f).trans (congrArg (fun x : ℕ => (x:ℤ)+1) eq)
  have a₀ := g.visited p (m+1) back (state 0) a f
  have k := t j f
  dsimp only at k
  rw [eq] at k
  simp only [item,act,cursor,carry_at j f.le,pos,(h i e).1,(h i e).2,k] at a₀
  exact a₀

end Gacs.Paper.Uniform.Scan
