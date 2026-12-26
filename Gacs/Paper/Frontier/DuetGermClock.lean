module

public import Gacs.Paper.Time19.PressureRipeRangeGerm
public import Gacs.Paper.Time19.PressureInbound
public import Gacs.Paper.Time19.PressureRipeRangePrice
public import Gacs.Paper.Frontier.DuetGermCost

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
open Control
open Ten (Input)
set_option maxRecDepth 4096
set_option maxHeartbeats 750000
noncomputable section

open Time19.Chase Time19.Chase.Pressure Time19.Chase.Pressure.Ripe
open Seventeen.Locus Gap15 Cradle Cradle.Glass Ribbon
variable {g : Goal} {j : MachineStage g} {o c x : ℤ} {v t q r : Time}


/-- Every internal germ age costs at least p₁ lower dwells, even
if part of it was earned by an ancestor at a different site. -/
theorem germClock : GermClock := by
  intro g j o x t start dry live inner home
  let i := (j.data x t).core.val.addr
  have localAddr : innerAddr j.s i.val := inner
  have site : Pressure.body j (axis j o) i.val = x := by
    change x - (i.val % (j.s.Q:ℤ)) * (j.s.B:ℤ) = o at home
    rw [Int.emod_eq_of_lt localAddr.1 localAddr.2] at home
    rw [Pressure.body,axis,←home]
    ring
  have atX : col j (axis j o) i.val t = j.data x t := by rw [col,site]
  have paid := withinBody start dry i localAddr (by rw [atX];exact live) (by rw [atX])
  rw [atX,ticksAt] at paid
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right _ _)) zero_le).trans paid
#print axioms germClock

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk

