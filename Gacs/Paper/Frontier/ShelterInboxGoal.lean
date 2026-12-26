module

public import Gacs.Paper.Frontier.ShelterTagged
public import Gacs.Paper.Frontier.WorkBandAllJobs

/-! §§19.1–5. Sample every source address at the actual start of
its decoder job, on either surviving evaluation. The program has
no access to an external choice of observation date. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading Loading.Adj
set_option maxRecDepth 3800
set_option maxHeartbeats 1600000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}


open Caller.Field Live.Parity.Height Live.Recover
namespace Record
def dates (p : Record e r) := moment (Ribbon.receiver305 g) j e.x p.a p.b

def column (d : Bool) : Fin 3 := if d then 2 else 0

def notice (p : Record e r) (d : Bool) (i : ℕ) := p.dates i (jobBegin j.s r (column d))

def safe (p : Record e r) (i n : ℕ) :=
  Arrived (Ribbon.receiver305 g) j e.x p.a p.b i n (p.dates i n)

def seen (p : Record e r) (d : Bool) :=
  Ribbon.readBand ((Ribbon.receiver305 g).headerWidth j.n) (Slot.retrieved d)
    (Serving.snap j e.x p.dates (jobBegin j.s r (column d)))
end Record

def picked (e : j.Task) (run : GTargets.actual) (init : j.startBirth) (other : Bool) : Choice :=
  physicalTags e run init other (read e run init other).notice

def canonical (e : j.Task) (run : GTargets.actual) (init : j.startBirth) : Choice :=
  picked e run init (decide (skip e run init = 1))

/-- Each address crosses every phase of the actual decoder
jobs and both side arguments are exactly these jobs' inputs after
applying the receiver. The resulting transition and its eventual
majority are separate proofs. -/
def InboxGoal : Prop :=
  ∀ (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} (e : j.Task)
    (run : GTargets.actual) (init : j.startBirth) (other : Bool),
    let p := read e run init other
    let w := select e run init (picked e run init other)
    let r := alternative (skip e run init) other
    (∀ i < j.s.Q, ∀ y n, jobBegin j.s r y ≤ n → n ≤ jobEnd j.s r y → p.safe i n) ∧
    (∀ d, (bareArg g e w).side d = p.seen d) ∧
    (∀ i < j.s.Q, ∀ d, receivesAt j e.x p.a p.b i r d (pin g e w d))

def PickGoal : Prop :=
  ∀ (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} (e : j.Task)
    (run : GTargets.actual) (init : j.startBirth),
    let k := skip e run init
    let r := alternative k (canonical e run init).other
    r ≠ k ∧ 0 < r.val ∧ ∀ y : Fin 3, y ≠ k → y.val ≤ r.val

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
