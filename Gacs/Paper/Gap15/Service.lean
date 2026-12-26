module

public import Gacs.Paper.Gap15.Sender

/-! G, §§15.12 and 15.16. Charge a delayed assignment on a real occupied column, also for age and recovery clocks. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Fields A}
    {n : ℕ} {b : Boundary p n}

variable {x : ℤ} {a b₀ : Time} {k : ℕ}

/-- A visible interval beginning with a switch. Nothing is
required of the counter or the initial update other than its
presence. The column may be observed inside the last dwell. -/
structure Occupation (A : Scene s S D) (x : ℤ) (a b : Time) : Prop where
  ground : Ground A
  start : switch A.h x a
  before : a ≤ b
  present : ∀ i ∈ Set.Icc a b, A.M.L.present (A.h x i)
  tests : checkedSwitches A x a b

namespace Occupation

/-- Extract a finite list of physical updates, including
one lower period per subsequent event and no clock charge
for the trailing partial dwell. -/
theorem history (c : Occupation A x a b₀) :
    ∃ t ≤ b₀, ∃ w : Span A.h x a t, A.h x t = A.h x b₀ ∧
      a+(w.n:Time)*A.M.P.lower ≤ t ∧
      (∀ i ≤ w.n, w.t i ∈ Set.Icc a b₀) ∧
      ∀ i < w.n, permittedWrite A (A.h x (w.t i)) (A.h x (w.t (i+1))) := by
  obtain ⟨t,u,v,z,q⟩ := latest c.ground.regular.right c.ground.regular.finite x b₀
  obtain ⟨w⟩ := enumerate c.ground.regular.finite c.start v (q _ c.before c.start)
  have e (j : ℕ) (l : j ≤ w.n) : w.t j ∈ Set.Icc a b₀ :=
    ⟨(w.member j l).1,(w.member j l).2.trans u⟩
  have nextTest (i : ℕ) (l : i < w.n) :
      Fourteen.armGuard A.M A.h x (w.t (i+1)) :=
    c.tests _ ⟨(e i l.le).1.trans_lt (w.consecutive i l).1,(e _ l).2⟩ (w.seen _ l)
  refine ⟨t,u,w,z.symm,?_,e,?_⟩
  · have paid (j : ℕ) (l : j ≤ w.n) : a+(j:Time)*A.M.P.lower ≤ w.t j := by
      induction j with
      | zero => simp [w.first]
      | succ j ih =>
        have cost := Fourteen.lower c.ground.tests (w.seen j (by omega))
          (w.consecutive j l) (c.present _ (e j (by omega))) (arm_direct _ (nextTest j l))
        rw [Nat.cast_succ,add_mul,one_mul,←add_assoc]
        exact (add_le_add_left (ih (by omega)) _).trans cost
    exact (paid _ le_rfl).trans w.last.le
  · intro i l
    exact prior_legal c.ground.regular.right (w.consecutive i l)
      (permitted c.ground.tests c.ground.regular.right c.ground.regular.finite
        (w.seen _ l.le) (w.consecutive i l) (c.present _ (e _ l.le)) (nextTest i l))

/-- A retained field cannot change before the assignment
delay. This uses its local transitions, including arbitrary
cancellations, with no premise about the observed elapsed time
or number of calls prior to the requested change. -/
theorem retention {V : Type} (c : Occupation A x a b₀) (value : S → V)
    (wait : S → ℕ) (init : k ≤ wait (A.h x a))
    (step : ∀ i ∈ Set.Icc a b₀, ∀ j ∈ Set.Icc a b₀,
      permittedWrite A (A.h x i) (A.h x j) → 1 < wait (A.h x i) →
      value (A.h x j) = value (A.h x i) ∧ wait (A.h x i) ≤ wait (A.h x j)+1) :
    value (A.h x b₀) = value (A.h x a) ∨ a+(k:Time)*A.M.P.lower ≤ b₀ := by
  obtain ⟨t,u,w,e,f,at₀,past⟩ := c.history
  rcases le_or_gt k w.n with h|h
  · exact Or.inr (le_trans (by gcongr) (f.trans u))
  have g (i : ℕ) (l : i ≤ w.n) :
      value (A.h x (w.t i)) = value (A.h x a) ∧ k ≤ wait (A.h x (w.t i))+i := by
    induction i with
    | zero => simp [w.first,init]
    | succ i ih =>
      obtain ⟨a₀,b₁⟩ := ih (by omega)
      obtain ⟨e₀,u₀⟩ := step _ (at₀ i (by omega)) _ (at₀ _ l)
        (past _ l) (by omega)
      exact ⟨e₀.trans a₀,by omega⟩
  have same := (g _ le_rfl).1
  rw [w.last,e] at same
  exact Or.inl same

end Occupation

end
end Gacs.Paper.Gap15
