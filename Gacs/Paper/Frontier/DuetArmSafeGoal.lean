module

public import Gacs.Paper.Time19.PressureRipeRangeGerm
public import Gacs.Paper.Time19.PressureInbound
public import Gacs.Paper.Time19.PressureRipeRangePrice
public import Gacs.Paper.Frontier.DuetPureWave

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


/-- The growth cells that reach the destination carry a clear
retirement bit, including the cell issued from just outside the body. -/
def ArmSafe : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o : ℤ} {t : Time},
    j.startBirth → Dry (g:=g) j o t → ∀ k < j.s.Q, ∀ D : Bool,
      let z := j.data (pitch j o k) t
      z.repair.addr.val = (k:ℤ)+sign D*j.s.Q →
      z.kind = .growth D → z.core.val.doomed = false

/-- The choice latched by a growing member has not been
overridden by retirement. A stale wish alone is insufficient. -/
def SafeIssuer : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o : ℤ} {t : Time},
    j.startBirth → Dry (g:=g) j o t → ∀ i : Address j.s, -1 ≤ i.val → i.val ≤ j.s.Q →
      ∀ D : Bool, let z := col j (axis j o) i.val t
      z.kind = .member → z.core.val.growing D = true →
      z.wish D = .growth D → z.core.val.doomed = false

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk

