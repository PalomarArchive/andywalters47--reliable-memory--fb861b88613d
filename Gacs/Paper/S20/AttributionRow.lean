module

public import Gacs.Paper.S20.Presentation

/-! §20.6 → §21.8. The structural snapshot behind a recent upper
observation already pays for the two-arm meeting at every point
between the first and last lower bases. No synchronous clock,
perfect payload, or further work period is needed. -/

@[expose] public section

namespace Gacs.Paper.Twenty.Attribution
open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen
open scoped Classical ENNReal
noncomputable section
variable {b : Bottom} (q : Scheme b) (w : Sample b)
    (n : ℕ) (x : ℤ) (a : ℕ)

/-- Any cohort, including a cohort straddling Finish, supplies the
actual occupied run up to every indicated lower base. -/
theorem span {z : ℤ} {v : Time}
    (h : cohort (q.read n) (hist (scheme q) n w) z v) {i : ℕ}
    (hi : i < (atLevel b n).Q) :
    Adjacent q w n v z (Nineteen.place (atLevel b n) z i) := by
  induction i with
  | zero =>
    rw [show Nineteen.place (atLevel b n) z 0 = z by simp [Nineteen.place]]
    have t := (h.2 0 hi).1
    simp only [Nineteen.place,Nat.cast_zero,zero_mul,add_zero] at t
    exact .first t
  | succ i ih =>
    have p : Nineteen.place (atLevel b n) z (i+1) =
        Nineteen.place (atLevel b n) z i + B b.plan.R n := by
      simp only [Nineteen.place,Nat.cast_add,Nat.cast_one,add_mul,one_mul,←add_assoc]
      rfl
    have t : live q w n v (Nineteen.place (atLevel b n) z (i+1)) := (h.2 (i+1) hi).1
    rw [p] at t ⊢
    exact .step (ih (by omega)) t

/-- The endpoint calculation retains the subtraction of one body.
Rounding the last base up to the end of its body is not justified
for the bracketing test. -/
theorem span_end {z : ℤ} {v : Time}
    (h : cohort (q.read n) (hist (scheme q) n w) z v) :
    Adjacent q w n v z (z+B b.plan.R (n+1)-B b.plan.R n) := by
  let s := atLevel b n
  have pos : 1 ≤ s.Q := by have := (stages s).1; omega
  have endpt : (z+(B b.plan.R (n+1):ℤ)-B b.plan.R n) = Nineteen.place s z (s.Q-1) := by
    change z+(s.next.B:ℤ)-s.B = _
    rw [Nineteen.place,(limits s).1,Nat.cast_sub pos,Nat.cast_one,Nat.cast_mul,sub_mul,one_mul]
    omega
  rw [endpt]
  exact span q w n h (show s.Q-1 < s.Q by omega)

/-- Pre-existing contact under a recent visible upper body gives
the required lower crossing at its last structural observation. -/
theorem covered_point {z : ℤ} {r : Time}
    (date : recent b.plan (n+1) a r)
    (up : live q w (n+1) r z) (lo : z ≤ x)
    (hi : x ≤ z+(B b.plan.R (n+1):ℤ)-B b.plan.R n) :
    crossed (scheme q) w n x a := by
  obtain ⟨d,last,_,_⟩ := actual (q.read n) _ (grid q w n) up
  have h : r ≤ d+upper b.plan.R (n+1) :=
    last.2.1.le.trans (add_le_add_right (look_fits (atLevel b n)) d)
  refine ⟨d,?_,?_,along q w n x d (span_end q w n last.2.2.1.2.2) lo hi⟩
  · exact last.1.trans (date.1.trans (Nat.cast_le.mpr (Nat.le_add_right _ _)))
  · unfold roomBefore
    have f := date.2
    rw [← NNReal.coe_lt_coe] at f
    rw [← NNReal.coe_le_coe] at h ⊢
    norm_num [p₀] at f h ⊢
    linarith

end
end Gacs.Paper.Twenty.Attribution
