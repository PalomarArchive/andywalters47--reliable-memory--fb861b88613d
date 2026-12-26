module

public import Gacs.Paper.Gap15.FirstCone

/-! G → F. Exclude a full early stamp on any sufficiently clean site directly from the age cone. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {i k : ℕ}

/-- This many quarter-dwell reads cover the full exceptional
startup interval, including the worst allowed dwell ratio. -/
def initialReads : ℕ := 2000000000000

theorem read_horizon (s : Level) :
    300000000002*s.high ≤ (initialReads:Time)*(s.low/4) := by
  have k := (limits s).2.2.2.2
  have low := (limits s).2.2.1
  unfold initialReads
  rw [← NNReal.coe_le_coe]
  simp only [← NNReal.coe_le_coe,← NNReal.coe_lt_coe,NNReal.coe_mul,
    NNReal.coe_ofNat,NNReal.coe_zero] at k low
  push_cast
  linarith

/-- All guards fit inside the earlier protected strip. -/
theorem initial_width (s : Level) (big : 400000000 ≤ s.plan.R) :
    25*initialReads ≤ s.Q ∧ initialReads < s.U ∧ 300000000002*s.high ≤ reachSpan s := by
  have large : 160000000000000000 ≤ s.Q :=
    (Nat.pow_le_pow_left big 2).trans
      (Nat.pow_le_pow_right (show 1 ≤ s.plan.R by omega) (show 2 ≤ s.n+2 by omega))
  unfold initialReads
  refine ⟨by omega,?_,?_⟩
  · unfold Level.U; omega
  unfold reachSpan
  apply mul_le_mul_of_nonneg_right _ zero_le
  exact_mod_cast (show 300000000002 ≤ 10000000*s.Q by omega)

namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d)

/-- A lower letter in a §19 stamp is an actual member and
cannot occur anywhere in a clean early cone. -/
theorem early_stamp (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (row : cohort j.r j.h y b) (addr : i < j.s.Q)
    (dry : deepPast j.s j.L j.h (Nineteen.place j.s y i) b)
    (short : b ≤ 300000000002*j.s.high) : False := by
  obtain ⟨width,room,span⟩ := initial_width j.s big
  have g : FirstGerm initialReads (j.data (Nineteen.place j.s y i) b) := by
    apply j.first_cone init room (short.trans (read_horizon j.s))
    intro z dist v date
    apply Fourteen.cover
    rintro t _ k ⟨w,h,bad⟩
    change w ∈ Ten.I j.s.B z true at h
    have sm : |z-z| ≤ (j.s.B:ℤ) := by simp
    have size := strip_site (s:=j.s) (inspect width dist) sm h
    have cost : b ≤ 0+reachSpan j.s := (short.trans span).trans le_add_self
    have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
    have margin : 0 < t+5*j.s.high := by positivity
    exact dry w size t (k.trans (add_le_add_left date _)) (inspection_time cost margin) bad
  have m : (j.data (Nineteen.place j.s y i) b).kind = .member := (row.2 i addr).2
  have germ := (g (by rw [m];trivial)).1
  exact Kind.noConfusion (m.symm.trans germ)

end Stage

end
end Gacs.Paper.Frontier
