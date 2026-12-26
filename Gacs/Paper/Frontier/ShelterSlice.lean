module

public import Gacs.Paper.Frontier.WorkBandCorrected
public import Gacs.Paper.Frontier.WorkBandMachine
public import Gacs.Paper.Frontier.HueKept
public import Gacs.Paper.Frontier.Receiver
public import Gacs.Paper.Frontier.RelayInstallGoal
public import Gacs.Paper.Frontier.RecoverPort
public import Gacs.Paper.Frontier.WorkBandWrites
public import Gacs.Paper.Frontier.RelayGoal
public import Gacs.Paper.Frontier.BankClock
public import Gacs.Paper.Frontier.WorkBandBoundary
public import Gacs.Paper.Frontier.WorkBandPay

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access
open Stage Stage.Ballot Stage.Pending Loading Loading.Post
set_option maxRecDepth 4100
set_option maxHeartbeats 2400000
variable (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} (e : j.Task)

/-- The only data to be selected are dates, never results, letters,
clock success or a desired uncorrupted output. Times at each address
are clipped to the actual task. The tape may start asynchronously. -/
structure Slice where
  reset : ℤ → ℕ
  stop : ℕ
  notice : Bool → ℕ → Time
  tag : Bool → ℕ → Time

def Slice.clock (s : Slice) (x : ℤ) : ℕ →o Time where
  toFun k := (min s.stop (max (s.reset x) k) : ℕ)
  monotone' _ _ le := Nat.cast_le.mpr (min_le_min_left _ (max_le_max_left _ le))

def clip (t : Time) := min e.v (max e.u t)

def rows (w : Slice) : Rows ℤ j.L.S :=
  fun k x => j.h (e.x+x*j.M.B) (clip g e (w.clock x k))

def inbox (w : Slice) (d : Bool) : Ribbon.Ink :=
  fun i => (Post.memory j e.x i (clip g e (w.notice d i))).narrow

def pin (w : Slice) (d : Bool) : Bool :=
  let sample := fun i => (Post.memory j e.x i (clip g e (w.tag d i))).narrow (Adj.rowRail d)
  Live.majority (sample (RelayVote.left j.s.Q)) (sample (RelayVote.mid j.s.Q))
    (sample (RelayVote.right j.s.Q))

def bareArg (w : Slice) : Ten.Input j.U.S :=
  let actual := Ribbon.physical ((Ribbon.receiver305 g).headerWidth j.n)
    (fun _ _ => false) (inbox g e w) (pin g e w)
  ⟨Nineteen.letter j.r.tracks (Nineteen.block j.s j.L j.h e.x e.u),actual.side,actual.adjacent⟩

/-- The program shows the word in the color of the row that holds it. -/
def arg (w : Slice) : Ten.Input j.U.S := Upper.dress (rowHue j e.x e.u) (bareArg g e w)

theorem arg_center (init : j.startBirth) (w : Slice) : (arg g e w).center = fromRow j.r j.h e.x e.u := by
  have cap := Post.firstCut (Ribbon.receiver305 g) j e (Assembly.receiver.room g) init
  have old : (Nineteen.letter j.r.tracks (Nineteen.block j.s j.L j.h e.x e.u)).2.1.kind ≠ .vac := fun gone =>
    taskOld g e init ((content_kind (Ribbon.receiver305 g) j).trans gone)
  exact (content_dye (Ribbon.receiver305 g) j old).symm.trans (Nineteen.retained_at j.gridline cap.self).symm

/-- The upper random bit is read from the capture. The deterministic
part is the requested computation. Proving that Finish installs it
on the actual strip is a separate physical obligation. -/
def projected (w : Slice) : j.U.S :=
  (j.U.L.rand (decoded j.r j.h e.x e.v),j.U.Tr (arg g e w))

def report (w : Slice) : j.Output :=
  ⟨arg g e w,projected g e w,w.clock,w.stop⟩

def paid (w : Slice) :=
  let f := Assembly.receiver.frame g j.n
  ∃ mark : ℕ → ℕ, mark f.time ≤ w.stop ∧
    ∀ i < f.time, mark i ≤ mark (i+1) ∧
      visits (Assembly.receiver.design g).toTower j.n (rows g e w) f.space (mark i) (mark (i+1))

def localCalls (w : Slice) :=
  published (Assembly.receiver.design g).toTower j.n (rows g e w) (Assembly.receiver.frame g j.n).space

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
