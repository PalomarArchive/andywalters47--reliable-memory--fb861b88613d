module

public import Gacs.Paper.Gap15.Horizon

/-! G → 16.1–3 and 15.12. Price both directions of the attribution chain inside the post-growth window. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {a t : Time}

/-- Time of J in upper periods per colony position, using
the long destruction charge of the two-stretch argument. -/
def attribUnits := 6*armCost + 9*(p₁+1)
def attribSpan (s : Level) : Time := destruction s + 9*tau p₁ s.high*s.Q
def budgetJ (s : Level) : ℕ := 6*attribUnits*s.Q
def lossJ (s : Level) : ℕ := budgetJ s + 3*delta+3

/-- Each full attribution interval costs at most budgetJ
quarter-dwells. No p₁ improvement for the clock rate is used. -/
theorem within_J (v : t ≤ a+attribSpan s) : byTime s a t (budgetJ s) := by
  have f := (limits s).2.2.2.2
  refine v.trans (add_le_add_right ?_ _)
  unfold attribSpan destruction tau budgetJ
  push_cast
  convert mul_le_mul_of_nonneg_left f (zero_le : (0:Time) ≤ attribUnits*s.Q/2) using 1
  · unfold attribUnits
    push_cast
    ring
  ring

/-- There is room to trace one side backwards through J
and the other forwards, with the initial opening and island
costs also charged. Neither an active germ nor an extension
under this age bound reaches the cut. -/
theorem funded.cover (h : funded s) :
    stopAt s + splitYears + 2*lossJ s < s.U-1 := by
  have e := h.fit.2.2
  have big := s.plan.large
  have dv : 210 ∣ s.plan.R := dvd_trans (dvd_mul_right _ _) s.plan.aligned
  have bound := Nat.le_of_dvd (by omega : 0 < s.plan.R) dv
  have g : 44100 ≤ s.Q :=
    (Nat.pow_le_pow_left bound 2).trans
      (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ s.n+2))
  have p : attribUnits = 846302829 := by decide
  have z : splitYears = 829375599360 := by decide
  unfold lossJ budgetJ
  rw [p,z]
  unfold shrinkAges at e
  unfold delta
  omega

/-- The short opening and the first full J are a subcase
of the same margin, including at the lowest level. -/
theorem funded.safeAge (h : funded s) {m : ℕ} (v : m ≤ splitYears + 2*lossJ s) :
    stopAt s + m < s.U-1 := by
  have := h.cover
  omega

end
end Gacs.Paper.Gap15
