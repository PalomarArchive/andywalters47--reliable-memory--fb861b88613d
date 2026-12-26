module

public import Gacs.Paper.Frontier.DuetPairRun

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

/-- One physical pitch holds its own saved votes across the hit. -/
def PaperBit (j : MachineStage g) (o : ℤ) (d : Bool) (w : Time)
    (f : Scalar.Symbols j.s) (k : Scalar.Bits j.s (Ribbon.receiver305 g).degree) :=
  let A := Ribbon.receiver305 g
  let i := Caller.offset j.s f k
  tapeAt (a:=A) j o i w (Slot.box Slot.util (Scalar.rail j.s f)) =
    Ribbon.symbols j.s A.scale (asleep j.s d) f k

/-- No second mask, perfect whole-colony run or unexposed interval
after the poll is supplied. This stops at the polling date w. -/
def PairPrint : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o y : ℤ} {t z v r : Time} {mask : Fin 2 → ℕ},
    FirstShield (g:=g) j o t mask →
    j.startBirth → j.startNear o t → captures j.r j.h o t → hitAt j.s j.L j.h o 0 false y z →
    z+1200*(j.s.Q:Time)*j.s.high < t →
    2*j.s.high ≤ v → t ≤ v+reachSpan j.s → v+267*j.s.high < r →
    r+40000*j.s.high = z →
    OlderRoute (g:=g) j o t ∨
    ∃ w d, w+1033*(j.s.Q:Time)*j.s.high = t ∧
      Ink (g:=g) j o v r d ∧ Ink (g:=g) j o (z+20*j.s.high) w d ∧
      (∀ k < j.s.Q, Rain.base j.s + 8000*j.s.Q ≤ posAge j (pitch j o k) w) ∧
      ∀ f : Scalar.Symbols j.s, Twenty.outside mask f.val →
        ∀ k, PaperBit (g:=g) j o (inkAt j o w) w f k

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

