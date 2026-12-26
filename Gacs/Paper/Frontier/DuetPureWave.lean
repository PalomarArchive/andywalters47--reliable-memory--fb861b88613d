module

public import Gacs.Paper.Time19.PressureRipeRangeGerm
public import Gacs.Paper.Time19.PressureInbound
public import Gacs.Paper.Time19.PressureRipeRangePrice
public import Gacs.Paper.Frontier.DuetArmCharged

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

open Stage Cradle.Splice Ridge
variable {D : Bool} {s : Level} {i : Address j.s}


theorem atPitch {k : ℕ} :
    Pressure.body j (axis j o) k = pitch j o k := by
  unfold Pressure.body axis pitch Nineteen.place
  ring

/-- No surviving channel can be part of the high vote. -/
theorem pureWave : PureWave := by
  intro g j o t a w d D start dry wt vote run k inside
  obtain ⟨raw,kg|kc⟩ := run.line k inside
  · exact kg
  have good : innerAddr j.s (k:ℤ) := ⟨by omega,Int.ofNat_lt.mpr inside⟩
  let i : Address j.s := ⟨(k:ℤ),by rw [Set.mem_Ico];omega⟩
  have now := armCharge (g:=g) (j:=j) (o:=o) (t:=w) start
    (fun r h => dry r (h.trans wt)) i good D
  change (col j (axis j o) k w).repair.addr.val = _ →
    TariffAt j.s D (k:ℤ) (col j (axis j o) k w) at now
  rw [col,atPitch] at now
  have cost : posAge j (pitch j o k) w + Fourteen.left (j.data (pitch j o k) w).death ≤
      j.s.compute + 300*leftward j.s D k := (now raw).2 kc
  have paid := Sprout.funds j
  have room := chargeRoom paid
  have last := paid.fit.2
  have high := (vote k inside).2
  have lo : leftward j.s D k ≤ j.s.Q := by unfold leftward;split <;> omega
  unfold Uniform.Live.Rain.base at high
  rw [show shrinkAges = 10200000000 by decide] at last
  omega

#print axioms pureWave

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk

