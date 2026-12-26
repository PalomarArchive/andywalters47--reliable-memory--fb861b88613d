module

public import Gacs.Paper.Time19.PressureRipeRangeGerm
public import Gacs.Paper.Time19.PressureInbound
public import Gacs.Paper.Time19.PressureRipeRangePrice
public import Gacs.Paper.Frontier.DuetSettleWindow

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


def leftward (s : Level) (D : Bool) (l : ℤ) :=
  (if D then (s.Q:ℤ)-1-l else l).toNat

/-- A growth arm has crossed the opening date. A channel can never
outwait computation by more than the toll to the outermost pitch. -/
def TariffAt (s : Level) (D : Bool) (l : ℤ) (z : Control.D s) :=
  (z.kind = .growth D → growAt s < z.repair.age.val) ∧
  (z.kind = .channel D →
    z.repair.age.val + Fourteen.left z.death ≤ s.compute + 300*leftward s D l)

def Toll (j : MachineStage g) (o : ℤ) (t : Time) :=
  ∀ i : Address j.s, innerAddr j.s i.val → ∀ D : Bool,
    (col j (axis j o) i.val t).repair.addr.val = i.val + sign D*j.s.Q →
      TariffAt j.s D i.val (col j (axis j o) i.val t)

def ArmCharge : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o : ℤ} {t : Time},
    j.startBirth → Dry (g:=g) j o t → Toll (g:=g) j o t

def PureWave : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o : ℤ} {t a w : Time} {d D : Bool},
    j.startBirth → Dry (g:=g) j o t → w ≤ t → Cradle.Splice.Voted j o a w d →
    FaceRun (g:=g) j o w D → ∀ k < j.s.Q, (j.data (pitch j o k) w).kind = .growth D

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk

