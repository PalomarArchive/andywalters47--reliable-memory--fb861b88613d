module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.ReceiptPreserveCommon
public import Gacs.Paper.Frontier.WorkBandFirstTrial
public import Gacs.Paper.Uniform.LiveFenceStore

/-! §§18–20.7. Successor pin for VERIFIER #4289, isolated terminal-order exception. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access Live.Parity Live.Parity.Height
open Fourteen Fifteen Seventeen Stage Stage.Ballot Stage.Pending
open Loading Loading.Post Caller.Field ClearLine Reserve Reserve.Mouth

namespace Landing
set_option maxRecDepth 3000

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
  {δ : ℝ} (j : Stage a.design δ)

/-- Every occupied old stamp has travelled in the indicated lane, is appropriately
marked for that leg, and is backed by two dwells of actual member service. There
is no equality of labels or upper bound on either label among these inputs. -/
def Positioned (fromRow intoRow : ℕ → ℤ) (k : Bool) (f : Live.Field) (v : Time) :=
  ∀ i, ClearLine.within j.s i →
    let x := ClearLine.physical j.s fromRow intoRow i
    ∀ z, box a j (j.h x v) k (land j.s i) f = some z →
      (∃ start, MemberRun j.A x start v ∧ start + 2*j.s.high ≤ v) ∧
      z.adj = land j.s i ∧ Mail.place j.s k z.target ≤ i ∧ i ≤ (j.s.Q:ℤ)+Mail.place j.s k z.target

/-- Only the leading register, after landing at its own destination, may
stand outside the usual order. No exemption at intermediate pitches. -/
def TransitOrder (src dst : ℕ → ℤ) (k : Bool) (f : Live.Field) (lo hi : Time) :=
  ∀ i u t h b c, ClearLine.within j.s i → lo ≤ u → t ≤ hi →
    PhysicalRead j.A (ClearLine.physical j.s src dst i) u t →
    (h = i-1 ∨ h = i) →
    journal a j src dst k f u h = some b →
    journal a j src dst k f u (h+1) = some c →
    h+1 = (j.s.Q:ℤ) + c.home ∨ ¬ClearLine.conflict b c

def Prior (o : ℤ) (k : Bool) (f : Live.Field) (lo base hi : Time) :=
  let src := indices a j (Post.body j o (!k)) k
  let dst := indices a j o k
  (∀ v ∈ Set.Icc lo hi, v < lo+j.s.high → Positioned a j src dst k f v) ∧
  (∀ n, n < j.s.Q → dated a j src dst k f lo (lo+j.s.high) base n) ∧
  TransitOrder a j src dst k f lo hi

structure Passage (o : ℤ) (lo : Time) (k : Bool) (n : ℕ)
    (start finish : Time) (head : ℕ) (beginAt anchor cut : Time) (ink : Ribbon.Ink) : Prop where
  path : Corridor a j o k start finish head beginAt cut
  first : lo ≤ beginAt
  entered : beginAt + j.s.high ≤ anchor
  till : anchor ≤ cut
  seed : ∀ m, m < j.s.Q → heightAt j o m anchor + 200*j.s.Q < Live.margin j.s
  age : Prior a j o k .age beginAt anchor cut
  flag : Prior a j o k .doomed beginAt anchor cut
  data : Prior a j o k .util beginAt anchor cut
  upper : ∀ m, m < j.s.Q → heightAt j (Post.body j o (!k)) m cut + Live.margin j.s ≤ j.s.process
  lower : ∀ m, m < j.s.Q → ∀ v ∈ Set.Icc anchor cut, n ≤ heightAt j o m v + 200*j.s.Q →
    Live.margin j.s < heightAt j (Post.body j o (!k)) m v
  aliveAt : ∀ m, m < j.s.Q → alive j o (!k) m anchor cut
  stable : ∀ m h, Post.uses j.s m h → unaltered j o (!k) m anchor cut h
    (ink m (Slot.box Slot.util h))

variable (goal : Goal) (level : Stage (Assembly.receiver.design goal) goal.val)
    (task : level.Task)
def Eligible (hi cut t : Time) (n : ℕ) (d : Bool) :=
  let x := momentInput goal level task t
  (∃ start finish head beginAt anchor ink,
    Passage (Ribbon.receiver305 goal) level task.x (seedAt level.s task.u) (!d) n
      start finish head beginAt anchor cut ink ∧
    Preserve.Exact (s:=level.s) (Ribbon.receiver305 goal).scale ink ∧
    level.paints (x.side d) (Ribbon.readBand ((Ribbon.receiver305 goal).headerWidth level.n) Slot.util ink) ∧
    x.adjacent d = true ∧
    ∀ p, (Post.memory level task.x (controlPitch level p) (seedAt level.s task.u)).latch.receiving = true) ∨
  (Preserve.Silent goal level task hi cut d ∧ ¬seenLetter level.U.L (x.side d))

def Supports (l : Log level.s level.L.S) :=
  ∀ i, First level l i → ∀ hi, Stretch level task.x (seedAt level.s task.u) hi (level.s.Q/2) →
    task.u ≤ hi → seedAt level.s task.u+(lead level.s:Time)*level.s.high ≤ hi → hi ≤ task.v →
    ∃ n cut base, Agenda level task.x (seedAt level.s task.u) hi n cut ∧
      Preserve.Ready goal level task base ∧ ∀ d, Eligible goal level task hi cut (l.msg i).time n d

/-- Positive obligation for the isolated terminal-order exception. The earlier
FenceTarget remains true for the original isolated guard. Its no-encounter
input excluded a legitimate wrap from the previous wave to the next one.
The direct local replay in TerminalProbe shows why the new pin permits this
case with the forward label at its own landing target. The conclusion spells out
WorkBand.Cycle.Shown from Frontier.frozenClear to avoid importing later results.
Frontier.receipts supplies l. The fields span, body, empty, frequent, reads,
early and routes supply Channels. The remaining inputs are startBirth and Supports
on the clear guarded task. Supports requires a common test agenda, initial listening
except at two short data intervals, and either quiet hidden mail or a live stable
donor at the first agreed date with the two-row geometry, timing, service, prior
stamp ages, ordering and residual direction checks in Passage. No frozenIsland
result is requested. No delivery, raw label validity or post-Compute output is assumed. -/
def PortTarget : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val) (e : j.Task)
    (_gate : Twenty.guarded j.r j.h e.x e.a true) (l : Log j.s j.L.S),
    e.clearWork → j.startBirth → Channels j e l → Supports g j e l →
    ∀ i, First j l i → ∀ hi, Stretch j e.x (seedAt j.s e.u) hi (j.s.Q/2) →
      e.u ≤ hi → seedAt j.s e.u+(lead j.s:Time)*j.s.high ≤ hi → hi ≤ e.v →
      j.sees (atMachine (Ribbon.receiver305 g) j e.x (seedAt j.s e.u) hi) =
      j.sees (intended j e (l.msg i))

/-- Original local branch. Inputs and switches are those of Live.move. -/
def previous (s : Level) (mode : Reading) (i : Ten.Input Card) (k land : Bool) (f : Live.Field) : Mutation :=
  let p := i.center.mail k land f
  let x := i.center.here
  let r := incoming s i k land f
  let free := Live.before mode x k land r.letter k && match p with
    | none => true
    | some a => ack s i k land f a || ((mode == .literal || land) && decide (x.addr = a.target))
  if !(Live.before mode x k land p k && ordered k p (forward s i k land f)) then .clear
  else if free && Live.before mode x k land p (!k) && ordered (!k) p r.letter then
    match r.letter with
    | some a => .move a r.bank
    | none => .clear
  else .keep

/-- Off the separately checked nonmember cyclic pair. Keep both old order checks and acknowledgements on nonterminal traffic,
all already ordered pairs including unchanged duplicates, and all literal calls.
Only addressed receiving registers, touching or extended, are exempt.
The adjacency bit describes the crossing, not delivery of a letter. -/
def Preserved : Prop :=
  ∀ (s : Level) (mode : Reading) (i : Ten.Input Card) (k l : Bool) (f : Live.Field),
    let old := i.center.mail k l f
    let fore := forward s i k l f
    let rear := (incoming s i k l f).letter
    let e := edge s i.center.here (i.side k).here k (i.adjacent k)
    relayPair s mode i.center.here k old fore = false →
    relayPair s mode i.center.here (!k) old rear = false →
    (mode = .literal ∨
      ((ordered k old fore = true ∨
        ¬(l = true ∨ e = .touching ∨ e = .extended) ∨
        ¬∃ z, fore = some z ∧ (i.side k).here.addr = z.target) ∧
       (ordered (!k) old rear = true ∨ l = false ∨
        ¬∃ z, old = some z ∧ i.center.here.addr = z.target))) →
      Live.move s mode i k l f = previous s mode i k l f

/-- Both physical compatibility and the clear first-trial ports are required. -/
def TerminalTarget : Prop := Preserved ∧ PortTarget

end Landing

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime




