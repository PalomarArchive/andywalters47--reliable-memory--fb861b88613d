module

public import Mine.WholeStart
public import Gacs.Paper.S17.ScarArea
public import Gacs.Paper.S17.PatchHit
public import Finish.RowOn
public import Finish.On.ShoulderLife
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead
public import Finish.Opening

/-! If a capture has to wait for a long settled row instead of two dwells,
the whole captured row, both true ends included, is clean when a strike
lands, however soon after the capture it comes. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {k : ℕ} {c t v z : Time}
namespace RecoveryWindow
variable (e : j.RecoveryWindow)

theorem long_history (size : 100000000000 ≤ j.s.Q) :
    900000000004*j.s.high ≤ attribSpan j.s := by
  refine le_trans ?_ (show destruction j.s ≤ attribSpan j.s from le_self_add)
  unfold destruction
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  have arm : 100 ≤ armCost := by decide
  have : 900000000004 ≤ 6*armCost*j.s.Q := by nlinarith
  exact_mod_cast this

/-- No earlier hit can reach the settled wait: an old one would belong to
another island, and a recent one is excluded by the capture itself. -/
theorem settled_guard (f : funded j.s) (size : 100000000000 ≤ j.s.Q)
    (first : e.Opening) (hit : e.impact v)
    (eq : z+900000000000*j.s.high = e.u) (stop : c ≤ e.v)
    (when₀ : c+3*j.s.high ≤ e.u ∨ c+20*j.s.high ≤ v) : j.pitchGuard e.y z c := by
  intro k on w date
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  apply Fourteen.cover
  rintro r low high ⟨y,side,bad⟩
  change w < r+4*j.s.high at low
  change r ≤ w+3*j.s.high at high
  have close : |y-Nineteen.place j.s e.y k| ≤ 5*(j.s.B:ℤ) := by
    rw [Ten.in_I] at side
    simp only [ite_true,show j.M.B=j.s.B from rfl] at side
    rw [abs_eq_max_neg]
    omega
  have back : e.u < r+attribSpan j.s := by
    refine lt_of_lt_of_le ?_ (add_le_add_right (long_history size) r)
    rw [← eq,show r+900000000004*j.s.high = (r+4*j.s.high)+900000000000*j.s.high by ring]
    exact add_lt_add_left (date.1.trans_lt low) _
  have late : r ≤ c+3*j.s.high := high.trans (add_le_add_left date.2 _)
  have seen : hitAt j.s j.L j.h e.y e.a false y r :=
    ⟨test_band on (y:=Nineteen.place j.s e.y k) (by simp) close,
      ⟨e.past f r back,late.trans ((add_le_add_left stop _).trans e.stop)⟩,bad⟩
  have near := (e.close_by hit ⟨y,seen⟩).1
  rcases when₀ with early|after
  · have old : r ≤ e.u := late.trans early
    apply first.quiet y seen.1 r (old.trans le_self_add) _ bad
    refine (hit.1.trans near).trans_le ?_
    rw [Fifteen.splitT,tau,←mul_assoc]
    have p : Fifteen.splitN Fifteen.paidIsland = 19668 := by decide
    rw [p,show p₂ = 2838 by rfl]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have bad := (after.trans_lt near).trans_le (add_le_add_left late _)
  rw [add_assoc,←add_mul] at bad
  exact bad.not_ge (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)

theorem cold_capture (f : funded j.s) (size : 100000000000 ≤ j.s.Q)
    (first : e.Opening) (hit : e.impact v)
    (eq : z+900000000000*j.s.high = e.u) (stop : c ≤ e.v)
    (when₀ : c+3*j.s.high ≤ e.u ∨ c+20*j.s.high ≤ v)
    (long : ∀ t ∈ Set.Icc z e.u, rowOn j.r j.h e.y t)
    (row : ∀ t ∈ Set.Icc e.u c, rowOn j.r j.h e.y t)
    (on : k < j.s.Q) (date : t ∈ Set.Icc (z+800000000000*j.s.high) c) :
    j.standby e.y k t := by
  have run : j.SolidOn e.y z c := ⟨le_self_add.trans (date.1.trans date.2),
    e.settled_guard f size first hit eq stop when₀,fun w h => by
      rcases le_total w e.u with l|l
      · exact long w ⟨h.1,l⟩
      · exact row w ⟨l,h.2⟩⟩
  exact run.reset_whole on date.1 date.2

end RecoveryWindow
#print axioms RecoveryWindow.cold_capture
end Stage
end
end Gacs.Paper.Frontier
