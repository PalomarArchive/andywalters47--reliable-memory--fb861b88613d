module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetSpineSector

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}

namespace FirstInk
variable {x X : ℤ} {p q : Time} {n : ℕ}

open Ridge Ridge.Barrier
variable {O : ℤ} {D : Bool}


open Stage.RecoveryWindow


open Spread
variable {m : ℕ} {dir : Bool}


namespace Spine

variable {y : ℤ}

namespace Window
variable (W : Window (g:=g) j o a t)
include W

/-- Apply the paid statement at a rolling origin, using the actual
later cohort for the inward pitch. No common future date is assumed. -/
theorem force (outer : sector j.s o y D)
    (inner : sector j.s o (site j y D 1) D)
    (floor : a+3320000000*j.s.high ≤ v) (roof : v ≤ a+9500000000*j.s.high)
    (member : belonging j.A o y v) :
    belonging j.A o (site j y D 1) v ∧ j.contact y D v := by
  have av := le_self_add.trans floor
  obtain ⟨x,eq⟩ := exists_add_of_le floor
  let z := a+x
  have cut : z+3320000000*j.s.high = v := by
    unfold z
    rw [add_right_comm _ x,←eq]
  have funds := Sprout.funds j
  have bound : v+4000000000*j.s.high ≤ a+14000000000*j.s.high := by
    apply (add_le_add_left roof _).trans
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  obtain ⟨k,pos,e⟩ := locatedSite outer (by decide : 1 ≤ 120)
  rw [e] at inner
  obtain ⟨r,vr,late,act⟩ :=
    Slices.earlier (surveyOfCoverage W.dry W.floor W.spent pos inner)
      (j.slice_bound funds) (Sprout.stamped W.row pos) av (bound.trans W.room)
  rw [←e] at act
  have span : r ≤ z+11000000000*j.s.high := by
    apply late.trans
    rw [←cut,add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have zone := W.zone outer (show a ≤ z from le_self_add) ((le_self_add.trans cut.le).trans vr.le)
    (late.trans bound) span
  have low := (warmCharge j.s z 44).trans ((paidBefore j.s z le_rfl).trans cut.le)
  obtain ⟨n,proof⟩ := zone.tests.classify (j.protocol funds) j.clearClock
    j.orders (i:=1) (by decide) (((geared j.s z).trans_le low).trans vr) le_rfl act
  have cnt := proof.limited
  change n ≤ 1+43 at cnt
  have use := inwardPaid (i:=0) zone (by omega) le_rfl proof v
    ⟨(paidBefore _ _ (by omega)).trans cut.le,vr.le⟩
  simpa only [site,ray_zero] using use (by simpa only [site,ray_zero] using member)

end Window

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

