module

public import Gacs.Paper.Frontier.DuetSafeIssuer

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


/-- Both physical tips are ordinary members of this same colony at
one date inside every sufficiently long subsequent interval. -/
def TwinTips (j : MachineStage g) (o : ℤ) (b t : Time) : Prop :=
  ∀ u, b+oldLag j.s j.s.Q ≤ u → u+11000000000*j.s.high ≤ t →
    ∃ v, u < v ∧ v ≤ u+7000000000*j.s.high ∧
      belonging j.A o (pitch j o 0) v ∧ belonging j.A o (pitch j o (j.s.Q-1)) v

/-- The two charges are for different sites, on the same history.
No survival assumption for the intervening transition. -/
def EndsReturn : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o x : ℤ} {t b : Time},
    Dry (g:=g) j o t → cohort j.r j.h o t → LastOwner (g:=g) j o x b t →
    4*j.s.high < b → TwinTips (g:=g) j o b t

/-- The remaining physical demand. Find a settled row before the
paid storage deadline, allowing loss and re-occupation of either tip. -/
def EndBridge : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o x : ℤ} {a w t b u : Time} {d D : Bool},
    j.startBirth → j.startNear o t → captures j.r j.h o t → NoHit (g:=g) j o →
    LastOwner (g:=g) j o x b t → 2*j.s.high ≤ a →
    a+267*j.s.high < w → w+1033*(j.s.Q:Time)*j.s.high = b →
    b = a+1200*(j.s.Q:Time)*j.s.high → Cradle.Splice.Voted j o a w d →
    u+500*(j.s.Q:Time)*j.s.high = b → (j.data x u).kind = .growth D →
    Twelve.colony x (atCell j.A ⟨x,u⟩).toHead = o →
    Mature (atCell j.A ⟨x,u⟩) (768*j.s.Q) → FaceRun (g:=g) j o w D →
    w+(j.s.compute:Time)*j.s.low ≤ t →
      TwinTips (g:=g) j o b t →
      ∃ v, b ≤ v ∧ v+900000000001*j.s.high ≤ t ∧ v+900000000001*j.s.high < w+(j.s.compute:Time)*j.s.low ∧
        Settling (g:=g) j o v

def EndClear : Prop := EndBridge → ArmWindow

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

