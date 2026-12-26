module

public import Gacs.Paper.Frontier.CradleBoundary
public import Gacs.Paper.Time19.PressureBoundEnds
public import Gacs.Paper.Frontier.CorridorCover
public import Gacs.Paper.Frontier.CorridorGoal

@[expose] public section

-- kept: only what the growth proof uses
/-! §§21.4, 21.11. For one protected interval on either side of the original exception, supply the colour at every later presence within range. -/
namespace Gacs.Paper.Frontier.Cradle.Corridor
open MeasureTheory Eleven Twelve Thirteen Fourteen SelfOrg Lift21
open Time19 Time19.Chase Time19.Chase.Pressure 
open scoped Control Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
variable {p : Design} {δ : ℝ} {r : Stage p δ} {x y z l h : ℤ} {t u : Time}
variable {g : Goal} {e : Round g}

theorem ink : InkGoal := by
  intro p δ r x y t input strip size init dist date time on
  have wide : 23*(r.s.B:ℤ) ≤ big p.plan r.n := by
    exact_mod_cast (Eleven.step p.plan.large r.n).bigW
  have bp : 0 < (r.s.B:ℤ) := by exact_mod_cast (limits r.s).2.1
  have slack := width r
  have place : ∀ z, |z-y| ≤ room r → Lift21.left p.plan r.n x ≤ z ∧
      z+(r.s.B:ℤ) ≤ Lift21.right p.plan r.n x := by
    intro z close
    rw [abs_le] at close dist
    change x-Lift21.guard*big p.plan r.n ≤ z ∧
      z+(r.s.B:ℤ) ≤ x+(Lift21.guard+2:ℤ)*big p.plan r.n
    norm_num [Lift21.guard,C₂,Twelve.span₀]
    omega
  have clean : SelfOrg.safe r.w r.n y (start p.plan r.n) t (room r) := by
    intro z close u high _
    obtain ⟨low,d⟩ := place z close
    apply input.clean z low (lt_of_lt_of_le (lt_add_of_pos_right _ bp) d) u
    · exact high.trans ((add_le_add_right (mul_le_mul_of_nonneg_right
        (by norm_num : (3:Time) ≤ 6) zero_le) _).trans (reserveSpan _ _ date))
    exact (show (endDate p.plan r.n:Time) < Ysize p.plan r.n*(Eleven.upper p.plan.R r.n:Time) by
      exact_mod_cast Time19.Chase.paidToZero p.plan r.n).trans_le le_add_self
  by_cases early : t ≤ start p.plan r.n
  · obtain ⟨atStart,same⟩ := Splice.hold r size
      (Splice.firstStill input size init (y:=y) (by omega)) early on
    have blue := strip y (by simp [room]; positivity)
    have msg := blue.2.2 y (start p.plan r.n) _ (by unfold SelfOrg.across; rw [sub_self,abs_zero];exact bp)
      ⟨le_rfl,by
        have pos : 0 < (Eleven.upper p.plan.R r.n:Time) := by exact_mod_cast (scales_pos p.plan.large r.n).2.2
        exact lt_add_of_pos_right _ (mul_pos (by positivity) pos)⟩ (r.display.mpr ⟨atStart,rfl⟩)
    exact same.symm.trans ((p.color r.n _).symm.trans (congrFun msg 0))
  have past : r.n = 0 ∨ (Eleven.upper p.plan.R r.n:Time) ≤ start p.plan r.n := by
    by_cases nz : r.n = 0
    · exact .inl nz
    right
    apply Nat.cast_le.mpr
    obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero nz
    rw [eq,start_next]
    norm_num [C₂,Twelve.span₀];omega
  obtain ⟨p₀,m⟩ := cover r init
  have got := SelfOrg.rewind r.w r.n p.orbit r.ok.1 p₀ m clean strip past r.s.Q
    (y:=y) (by unfold spaceLeft room; rw [sub_self,abs_zero,zero_add]; exact le_rfl) (le_of_not_ge early) le_rfl time
    (r.display.mpr ⟨on,rfl⟩)
  exact (p.color r.n _).symm.trans (congrFun got 0)

end
end Gacs.Paper.Frontier.Cradle.Corridor

