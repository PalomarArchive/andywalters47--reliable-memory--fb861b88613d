module

public import Gacs.Paper.Frontier.DuetTwo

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

/-- One fixed symbol mask common to the predecessor and the two surviving votes. -/
def Shield (e : j.Task) (s : Six.Schedule (completed e).window) (scar : Fin 2 → ℕ) :=
  scar 0 = 0 ∧ ∀ p, Twenty.outside scar p → p < checks j.s + 8 →
    ∀ bit, bit < 54*j.s.P →
      Curtain.carries (completed e).window (54*j.s.P*p+bit) e.u s.summit

/-- If the preceding writer supplied a codeword outside this one mask,
even a strike during Legalize cannot change what an intact pass reads. -/
def StruckHome : Prop :=
  ∀ (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    (s : Six.Schedule (completed e).window) {r : Fin 3} (p : Record e r),
    j.startBirth → fitsSix e s r p → ∀ scar, Shield e s scar →
    conforms (s:=j.s) (Ribbon.receiver305 g).scale scar (scanAt (Ribbon.receiver305 g) j e.x e.u) →
    p.home = Nineteen.letter j.r.tracks (Nineteen.block j.s j.L j.h e.x e.u)


end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

