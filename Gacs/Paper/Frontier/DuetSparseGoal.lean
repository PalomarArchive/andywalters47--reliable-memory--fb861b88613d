module

public import Gacs.Paper.Frontier.DuetReadScar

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

open MailTime MailTime.Preserve


/-- Keep only those columns whose actual Hold write must still
arrive at capture. The other columns can be completely lost. -/
def Carried (e : j.Task) (b : Time) (scar : Fin 2 → ℕ) : Prop :=
  ∀ f : Scalar.Symbols j.s, Twenty.outside scar f.val →
    ∀ k : Scalar.Bits j.s (Ribbon.receiver305 g).degree,
    let i := Caller.offset j.s f k
    Caller.Protected (Ribbon.receiver305 g) j (Nineteen.place j.s e.x i) b e.u ∧
    j.s.growing ≤ (stateRow j.r j.h e.x b i).age.val

/-- Only an actual protected suffix for unmasked symbols is
needed after Process. No ideal input or correct output is assumed. -/
def SparseProcess : Prop :=
  ∀ {g : Goal} (j : Stage (Assembly.receiver.design g) g.val) (e : j.Task)
    {a b : Time} {m : ℕ} {scar : Fin 2 → ℕ},
    let A := Ribbon.receiver305 g
    j.startBirth → Caller.Field.Survey A j e.x a b m → ¬Caller.Field.wipe A j e.x a b →
    Carried e b scar →
    conforms (s:=j.s) A.scale scar (scanAt A j e.x e.u)

/-- The same proof works whenever the late Hold bank is the
encoding of arbitrary bits outside this one common mask. -/
def LateBank (e : j.Task) (b : Time) (scar : Fin 2 → ℕ) :=
  let A := Ribbon.receiver305 g
  ∃ bits, ∀ f : Scalar.Symbols j.s, Twenty.outside scar f.val →
    ∀ k : Scalar.Bits j.s A.degree,
    Caller.held A j (Caller.Field.atPitch A j e.x b (Caller.offset j.s f k))
      (Scalar.rail j.s f) = Caller.Field.encoded j.s A.scale bits f k

def LateWriter : Prop :=
  ∀ {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} (e : j.Task)
    {b : Time} {scar : Fin 2 → ℕ}, j.startBirth → LateBank e b scar → Carried e b scar →
    conforms (s:=j.s) (Ribbon.receiver305 g).scale scar
      (scanAt (Ribbon.receiver305 g) j e.x e.u)

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

