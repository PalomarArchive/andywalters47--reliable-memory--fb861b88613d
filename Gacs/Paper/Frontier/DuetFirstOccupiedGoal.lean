module

public import Gacs.Paper.Frontier.DuetPollLetters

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

/-- An upper latent letter that has been read once stays occupied
through the first upper horizon. No startBirth at that level. -/
def FirstOccupancy : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o : ℤ} {v t : Time} {d : Bool},
    Stage.evaluated Assembly.receiver g j → j.startCapture o t →
    v ≤ t → decoded j.r j.h o v = asleep j.s d → v = t

/-- One settled candidate since last ownership already forces this
to be the correct physical read. The same mask pays at both dates. -/
def FromSettled : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o x : ℤ} {a w t b v : Time} {d : Bool}
    {m : Fin 2 → ℕ}, Stage.evaluated Assembly.receiver g j → j.startBirth →
    j.startCapture o t → FirstShield (g:=g) j o t m → Dry (g:=g) j o t →
    LastOwner (g:=g) j o x b t → 2*j.s.high ≤ a → a+267*j.s.high < w →
    w+1033*(j.s.Q:Time)*j.s.high = b → b = a+1200*(j.s.Q:Time)*j.s.high →
    Cradle.Splice.Voted j o a w d → b ≤ v → v ≤ t → v < w+(j.s.compute:Time)*j.s.low →
    candidate j.r j.h o v → patient j.r j.h o v → Letters (g:=g) j o t (inkAt j o w) m

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

