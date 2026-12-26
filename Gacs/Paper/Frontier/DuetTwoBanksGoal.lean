module

public import Gacs.Paper.Frontier.DuetPostStrike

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

/-- The physical columns which must be paid to transport the
pre-conversion colour in both time directions around a single hit. -/
def Ink (j : MachineStage g) (o : ℤ) (a b : Time) (d : Bool) :=
  ∀ i < j.s.Q, Cradle.Splice.Dye j.A (pitch j o i) o a b d

/-- From the first capture itself. The only lost interval is a
constant multiple of H, independent of the level or symbol width.
The earlier owner case is left explicit. No uninterrupted print,
clean vote, chosen scar or common colour is assumed. -/
def TwoBanks : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o y : ℤ} {t z v r : Time},
    j.startNear o t → captures j.r j.h o t → hitAt j.s j.L j.h o 0 false y z →
    z+1200*(j.s.Q:Time)*j.s.high < t →
    2*j.s.high ≤ v → t ≤ v+reachSpan j.s → v+j.s.high < r →
    r+40000*j.s.high = z →
    OlderRoute (g:=g) j o t ∨
    ∃ w d, w+1033*(j.s.Q:Time)*j.s.high = t ∧
      Ink (g:=g) j o v r d ∧ Ink (g:=g) j o (z+20*j.s.high) w d ∧
      ∀ k < j.s.Q, Rain.base j.s + 8000*j.s.Q ≤ posAge j (pitch j o k) w

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

