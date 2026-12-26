module

public import Gacs.Paper.Frontier.DuetArmOrder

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

def ClearStart : Prop :=
  ArmWindow → ∀ {g : Goal} {j : MachineStage g} {o : ℤ} {t : Time} {m : Fin 2 → ℕ},
    FirstShield (g:=g) j o t m → j.startBirth → Stage.evaluated Assembly.receiver g j →
    j.startCapture o t → Entry j o t → NoHit (g:=g) j o →
    ∃ d, Letters (g:=g) j o t d m

/-- Direct hits that are still needed by this field. A late direct hit
has the stronger actual older-ownership trace available. -/
def ImpactStart : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o y : ℤ} {t z : Time} {m : Fin 2 → ℕ},
    FirstShield (g:=g) j o t m → j.startBirth → MailTime.seen g j →
    Stage.evaluated Assembly.receiver g j → j.startCapture o t → Entry j o t →
    ¬ Ordinary g j o t → hitAt j.s j.L j.h o 0 false y z →
    (t ≤ z+100000000*j.s.high → OlderRoute (g:=g) j o t) →
    ∃ d m', Letters (g:=g) j o t d m'

def StartAssembly : Prop := ArmWindow → ImpactStart → Cradle.Glass.EarlyRest

/-- A measured source of settlement. An unbroken band of three
dwells is sufficient with one young site. -/
def Settling (j : MachineStage g) (o : ℤ) (v : Time) :=
  (∀ h ∈ Set.Icc v (v+900000000001*j.s.high), members j.r j.h o h) ∧
  ∃ k < j.s.Q, 4*posAge j (pitch j o k) v + 8000000000048 ≤ j.s.Q

def SettleWindow : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o : ℤ} {a w b t v : Time} {d : Bool}, j.startNear o t →
    NoHit (g:=g) j o → b ≤ v → v+900000000001*j.s.high ≤ t →
    2*j.s.high ≤ a → a+267*j.s.high < w → w ≤ b →
    Cradle.Splice.Voted j o a w d → v+900000000001*j.s.high < w+(j.s.compute:Time)*j.s.low →
    Settling (g:=g) j o v →
    ∃ y, b ≤ y ∧ y ≤ v+900000000001*j.s.high ∧ candidate j.r j.h o y ∧ patient j.r j.h o y

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

