module

public import Gacs.Paper.Gap15.ClockFloor
public import Gacs.Paper.S17.ApertureEdge
public import Gacs.Paper.S17.Relight.ScarWindow
public import Finish.RowOn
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

/-! §17.2. For a strike with a clear pitch of slack inside each rim, the geometry and age inputs to the interior recovery proof follow from the actual pitch interval and elapsed time. -/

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
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

namespace RecoveryWindow
variable {e : j.RecoveryWindow}



/-- A deep interior hit occupies at most nineteen pitches and
has had room for a clean clock wave before the strike.
The remaining two pitches are unstruck local donors. -/
structure Padded (e : j.RecoveryWindow) (r : Rims j.s) (v : Time) : Prop where
  insetL : 150089 ≤ r.L
  insetR : r.R+150089 ≤ j.s.Q
  occupied : r.L < r.R
  sites : ∀ k < j.s.Q, e.scar k → r.L < k ∧ k+1 < r.R
  mature : e.u+(66*j.s.Q+66:Time)*j.s.high ≤ v
  floor : Shift.back = 0 ∨ ∀ t, t ≤ v → v ≤ t+20*j.s.high → ∀ k, recessed j.s (150024+64) k →
    150024 ≤ (stateRow j.r j.h e.y t k).age.on

namespace Urgent
variable (q : e.Urgent i v a b)
include q

omit q in
theorem row_old {x : ℤ} {t : Time} (e : Shift.back = 0) (m : rowOn j.r j.h x t) : members j.r j.h x t := by
  rename_i z
  obtain ⟨n⟩ := z
  change n = 0 at e
  subst e
  exact rowOn.plain m

theorem earlyFloor {n : ℕ} (still : Shift.back = 0) (old : e.u+(66*j.s.Q+46:Time)*j.s.high ≤ b)
    (seat : recessed j.s (n+64) k) : n ≤ (stateRow j.r j.h e.y b k).age.on := by
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have past : e.u < b := lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos (by positivity) pos)) old
  obtain ⟨z,zu,solid⟩ := q.prefixRow past
  rw [on_still still]
  have plain : j.Solid e.y z b := ⟨solid.order,solid.guard,fun t h => row_old still (solid.row t h)⟩
  refine plain.low_age q.core.inner ?_ ((add_le_add_left (le_self_add.trans zu.le) _).trans old) seat
  intro w h
  rcases le_total w e.u with early|late
  · have low := (q.first.young i q.core w early
      ((zu.ge.trans (add_le_add_left h.1 _)).trans (add_le_add_right two_settle w))).below
    unfold belowAtOn at low
    rw [on_still still] at low
    exact low
  have safe := q.safeAge w ⟨late,h.2.le.trans (q.land.drySide.le.trans le_self_add)⟩
  unfold beforeEndOn at safe
  rw [on_still still] at safe
  unfold belowAt
  omega

theorem positioned {r : Rims j.s} (window : e.Padded r v) : e.Rising r v b := by
  obtain ⟨l,rgt,gap,sites,late,floor⟩ := window
  have order : e.u+(66*j.s.Q+46:Time)*j.s.high ≤ b := by
    apply le_of_add_le_add_right (a:=20*j.s.high)
    have h := late.trans q.land.room
    rw [add_assoc,←add_mul,add_assoc,show (46:Time)+20=66 by norm_num]
    exact h
  have elapsed : e.u+800000000020*j.s.high ≤ v := by
    have size := q.core.size
    refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_right ?_ zero_le) _) late
    exact_mod_cast (show 800000000020 ≤ 66*j.s.Q+66 by omega)
  refine ⟨by omega,by omega,gap,?_,elapsed,?_,?_⟩
  · intro k on outside
    refine ⟨on,fun h => by have := sites k on h;omega,?_⟩
    by_cases mid : Stage.inside j.s k delta
    · exact .inr mid
    left
    have size := q.core.size
    unfold Stage.inside delta at mid
    refine ⟨on,?_,?_⟩
    · intro z n low hit
      have := sites n (by omega) hit
      unfold center at z
      omega
    intro z n valid low hit
    have := sites n valid hit
    unfold center at z
    omega
  · intro k lip
    have := lip.2
    rcases floor with still|floor
    · exact q.earlyFloor still order (by unfold recessed;omega)
    exact floor b (q.land.drySide.le) q.land.room k (by unfold recessed;omega)
  · intro k dir h
    cases dir
    · refine ⟨r.R-1,⟨by omega,fun z => by have := sites _ (by omega) z;omega,
        .inr (by unfold Stage.inside delta;omega)⟩,by unfold recessed;omega,?_⟩
      simp only [mouth,Bool.false_eq_true,ite_false] at h ⊢
      omega
    refine ⟨r.L,⟨by omega,fun z => by have := sites _ (by omega) z;omega,
        .inr (by unfold Stage.inside delta;omega)⟩,by unfold recessed;omega,?_⟩
    exact h.2.2.symm
end Urgent
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
