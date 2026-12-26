module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.ReceiptPreserveCommon
public import Gacs.Paper.Frontier.WorkBandFirstTrial
public import Gacs.Paper.Uniform.LiveFenceStore

/-! §§18–20.7. Pin for VERIFIER #4289 on the isolated address check. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access Live.Parity Live.Parity.Height
open Fourteen Fifteen Seventeen Stage Stage.Ballot Stage.Pending
open Loading Loading.Post Caller.Field ClearLine Reserve Reserve.Mouth

namespace Checkpoint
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

def Prior (o : ℤ) (k : Bool) (f : Live.Field) (lo base hi : Time) :=
  let src := indices a j (Post.body j o (!k)) k
  let dst := indices a j o k
  (∀ v ∈ Set.Icc lo hi, v < lo+j.s.high → Positioned a j src dst k f v) ∧
  (∀ n, n < j.s.Q → dated a j src dst k f lo (lo+j.s.high) base n) ∧
  ¬trouble a j o k f lo hi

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

/-- Positive obligation for the isolated guard. The conclusion spells out
WorkBand.Cycle.Shown from Frontier.frozenClear to avoid importing later results.
Frontier.receipts supplies l. The fields span, body, empty, frequent, reads,
early and routes supply Channels. The remaining inputs are startBirth and Supports
on the clear guarded task. Supports requires a common test agenda, initial listening
except at two short data intervals, and either quiet hidden mail or a live stable
donor at the first agreed date with the two-row geometry, timing, service, prior
stamp ages, ordering and residual direction checks in Passage. No frozenIsland
result is requested. No delivery, raw label validity or post-Compute output is assumed. -/
def FenceTarget : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val) (e : j.Task)
    (_gate : Twenty.guarded j.r j.h e.x e.a true) (l : Log j.s j.L.S),
    e.clearWork → j.startBirth → Channels j e l → Supports g j e l →
    ∀ i, First j l i → ∀ hi, Stretch j e.x (seedAt j.s e.u) hi (j.s.Q/2) →
      e.u ≤ hi → seedAt j.s e.u+(lead j.s:Time)*j.s.high ≤ hi → hi ≤ e.v →
      j.sees (atMachine (Ribbon.receiver305 g) j e.x (seedAt j.s e.u) hi) =
      j.sees (intended j e (l.msg i))

end Checkpoint

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

