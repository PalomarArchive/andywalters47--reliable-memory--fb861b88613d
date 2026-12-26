module

public import Gacs.Paper.Gap15.Transit

/-! G → 15.16 and 15.12. Strict order goes backwards along two opposite boundary traces with a common end. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {D : BandData} {T : Time} {n m : ℕ}

namespace EdgeTrace
variable (a : EdgeTrace D true T n) (b : EdgeTrace D false T m)

/-- At any pair of visits overlapping in time, strict
separation implies the same strict order at the shared initial
instant. Equality of jump dates is handled by the simultaneous
death argument, with no choice of an order for those deaths. -/
theorem back (same : a.t 0 = b.t 0) (i j : ℕ) (u : i ≤ n) (v : j ≤ m)
    (right : i < n → b.t j < a.t (i+1))
    (left : j < m → a.t i < b.t (j+1))
    (gap : -b.x j < a.x i) : -b.x 0 < a.x 0 := by
  have f : ∀ x ≤ n, a.t 0 ≤ a.t x := by
    intro x
    induction x with
    | zero => exact fun _ => le_rfl
    | succ x ih => exact fun h => (ih (by omega)).trans (a.strict x h).le
  have g : ∀ x ≤ m, b.t 0 ≤ b.t x := by
    intro x
    induction x with
    | zero => exact fun _ => le_rfl
    | succ x ih => exact fun h => (ih (by omega)).trans (b.strict x h).le
  suffices ∀ r : ℕ, ∀ i j, i+j = r → i ≤ n → j ≤ m →
      (i < n → b.t j < a.t (i+1)) → (j < m → a.t i < b.t (j+1)) →
      -b.x j < a.x i → -b.x 0 < a.x 0 from this _ i j rfl u v right left gap
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro i j size h k y z l
    rcases lt_trichotomy (a.t i) (b.t j) with c|c|c
    · cases j with
      | zero => exact (c.not_ge (same.ge.trans (f _ h))).elim
      | succ j =>
        exact ih (i+j) (by omega) i j rfl h (by omega)
          (fun t => (b.strict j k).trans (y t)) (fun _ => c)
          (oneLeft a b h k c.le y l)
    · cases i with
      | zero =>
        cases j with
        | zero => exact l
        | succ j =>
          exact ((b.strict j k).not_ge (c.ge.trans (same.le.trans (g j (by omega))))).elim
      | succ i =>
        cases j with
        | zero =>
          exact ((a.strict i h).not_ge (c.le.trans (same.ge.trans (f i (by omega))))).elim
        | succ j =>
          exact ih (i+j) (by omega) i j rfl (by omega) (by omega)
            (fun _ => (b.strict j k).trans_eq c.symm)
            (fun _ => (a.strict i h).trans_eq c) (simultaneous a b h k c l)
    cases i with
    | zero => exact (c.not_ge (same.le.trans (g _ k))).elim
    | succ i =>
      exact ih (i+j) (by omega) i j rfl (by omega) k (fun _ => c)
        (fun t => (a.strict i h).trans (z t)) (oneRight a b h k c.le z l)

/-- Two inward-moving boundary traces ending in distinct
ordered positions must already have had that order at the
common start, regardless of any intermediate reversals. -/
theorem noncrossing (same : a.t 0 = b.t 0) (gap : -b.x m < a.x n) :
    -b.x 0 < a.x 0 :=
  a.back b same n m le_rfl le_rfl (by simp) (by simp) gap

end EdgeTrace

end
end Gacs.Paper.Gap15
