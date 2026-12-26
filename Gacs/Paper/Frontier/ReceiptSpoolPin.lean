module

public import Gacs.Paper.Frontier.ReceiptDatePorts

/-! §18.1–4. Physical nonterminal order, VERIFIER #4289. Positive pin. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen Stage Stage.Ballot
open Live.Mail Live.Mail.Drain ClearLine
namespace Spool
set_option maxRecDepth 3000

/-- Proof bookkeeping only. Across an empty register remember the next
eligible origin. This does not add an input to the machine. -/
inductive Mark where
  | hollow (n : ℤ)
  | ink (p : Token)
  deriving DecidableEq

open Mark

def cell : Mark → Option Token
  | hollow _ => none
  | ink p => some p

def good (q i : ℤ) : Mark → Prop
  | hollow n => 0 ≤ n ∧ n ≤ i ∧ n < q ∧ (q ≤ i+1 → n = q-1)
  | ink p => Scope q i p

/-- Each edge compares the two actual tags, or the admissible successor
at a blank. An origin starts a new wave only on the sending half. -/
def fits (q i : ℤ) : Mark → Mark → Prop
  | hollow h, hollow m => h = m ∨ (i+1 < q ∧ h = i ∧ m = i+1)
  | hollow h, ink b =>
    (i+1 < q ∧ (b.home = h+1 ∨ (h = i ∧ b.home = 0))) ∨
    (q ≤ i+1 ∧ h = q-1 ∧ b.home+q = i+1)
  | ink a, hollow m => a.home = m
  | ink a, ink b => a = b ∨ b.home = a.home+1 ∨ (a.home = q-1 ∧ b.home+q = i+1)

def Row (q : ℤ) (r : ℤ → Mark) :=
  (∀ i, 0 ≤ i → i+1 < 2*q → good q i (r i)) ∧
  (∀ i, 0 ≤ i → i+2 < 2*q → fits q i (r i) (r (i+1)))

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
    {src dst : ℕ → ℤ} {k : Bool} {f : Live.Field} {lo hi : Time}

def Inlet (src dst : ℕ → ℤ) (k : Bool) (f : Live.Field) (lo hi : Time) :=
  ∃ r, Row j.s.Q r ∧
    ∀ i, 0 ≤ i → i+1 < 2*(j.s.Q:ℤ) →
    ∀ t ∈ Set.Icc lo hi, t = lo ∨ (lo ≠ 0 ∧ t < lo+j.s.high) →
      journal a j src dst k f t i = cell (r i)

/-- Only a waiting, already acknowledged, nonfinal head on a blank
rear uses the sender's two-Q age guard. -/
def LeadPrice (src dst : ℕ → ℤ) (k : Bool) (f : Live.Field) (lo hi : Time) :=
  let i := (j.s.Q:ℤ)-1
  let h := ClearLine.physical j.s src dst i
  ∀ u t, lo ≤ u → t ≤ hi → PhysicalRead j.A h u t →
    ∀ p, journal a j src dst k f u i = some p → p.home ≠ 0 →
      journal a j src dst k f u (i-1) = none →
      journal a j src dst k f u (i+1) = some p →
        ageAt j h u < j.s.growing ∧ ageAt j h u ≤ p.time+2*j.s.Q ∧ p.time ≤ ageAt j h u+2*j.s.Q

/-- §18.1–4 → Landing.TransitOrder in Freshness.Prior, active branch of
the agreement proof of Frontier.commonLatch. On an actual oriented route,
a compatible row covering the old reads, including blanks and coherent
in-flight tags, and the two-Q leading age test should suffice for all
nonterminal observations. No phases, synchronized commits, arrival,
or future order assumed. The last receiver can contain any scoped stamp.
The silent first row is a second, concrete entry case.

Four local inputs are Route, seedSafe, Inlet, LeadPrice. The entry variant
replaces seedSafe and Inlet with on-strip silence through the first old
reads. Frontier.commonLatch supplies startBirth and
seen. Its remaining local input is the two-sided plan at a common date
in the first sixteenth, with the active and silent alternatives listed
in CommonPlan. Neither a receipt log nor the seven channel inputs are
used. Nothing about the struck branch or damage-created incompatible labels follows. -/
def OrderTarget : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) (src dst : ℕ → ℤ) (k : Bool) (f : Live.Field) (lo hi : Time),
    Route a j src dst k f lo hi → LeadPrice a j src dst k f lo hi →
      (seedSafe a j src dst k f lo hi → Inlet a j src dst k f lo hi →
       Landing.TransitOrder a j src dst k f lo hi) ∧
      ((∀ i, ClearLine.within j.s i → ∀ t ∈ Set.Icc lo hi,
        t = lo ∨ (lo ≠ 0 ∧ t < lo+j.s.high) →
        box a j (j.h (ClearLine.physical j.s src dst i) t) k (land j.s i) f = none) →
       Landing.TransitOrder a j src dst k f lo hi)

open Live.Parity Live.Parity.Height Stage.Pending
open Loading Loading.Post Caller.Field Reserve Reserve.Mouth
def Prior (o : ℤ) (k : Bool) (f : Live.Field) (lo hi : Time) :=
  let src := indices a j (Post.body j o (!k)) k
  let dst := indices a j o k
  (∀ v ∈ Set.Icc lo hi, v < lo+j.s.high → Freshness.Facing a j src dst k f v) ∧
  Inlet a j src dst k f lo hi ∧ LeadPrice a j src dst k f lo hi

structure Passage (o : ℤ) (lo : Time) (k : Bool) (n : ℕ)
    (start finish : Time) (head : ℕ) (beginAt anchor cut : Time) (ink : Ribbon.Ink) : Prop where
  path : Corridor a j o k start finish head (Freshness.settledBy j.s beginAt) cut
  warm : EarlyStrip.margin j start ≤ beginAt
  rim : ∀ t ∈ Set.Icc beginAt (Freshness.settledBy j.s beginAt), Post.shutEnd j (Post.body j o (!k)) (!k) t
  tail : ∀ t ∈ Set.Icc beginAt (Freshness.settledBy j.s beginAt), Post.shutEnd j o k t
  first : lo + 2*j.s.high ≤ beginAt
  entered : Freshness.settledBy j.s beginAt + j.s.high ≤ anchor
  till : anchor ≤ cut
  seed : ∀ m, m < j.s.Q → heightAt j o m anchor + 200*j.s.Q < Live.margin j.s
  age : Prior a j o k .age beginAt cut
  flag : Prior a j o k .doomed beginAt cut
  data : Prior a j o k .util beginAt cut
  upper : ∀ m, m < j.s.Q → heightAt j (Post.body j o (!k)) m cut + Live.margin j.s ≤ j.s.process
  lower : ∀ m, m < j.s.Q → ∀ v ∈ Set.Icc anchor cut, n ≤ heightAt j o m v + 200*j.s.Q →
    Live.margin j.s < heightAt j (Post.body j o (!k)) m v
  aliveAt : ∀ m, m < j.s.Q → alive j o (!k) m anchor cut
  stable : ∀ m h, Post.uses j.s m h → unaltered j o (!k) m anchor cut h
    (ink m (Slot.box Slot.util h))
  credit : creditLine a j (ClearLine.indices a j (Post.body j o (!k)) k) k .age beginAt cut
  /-- The two rows have one color where they touch. -/
  hue : ∀ n, n+1 = j.s.Q → ∀ u ∈ Set.Icc beginAt cut,
    (j.data (ClearLine.indices a j (Post.body j o (!k)) k n) u).core.val.color = (j.data (ClearLine.indices a j o k 0) u).core.val.color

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


def CommonPlan :=
  ∀ task : level.Task, task.clearWork → Twenty.guarded level.r level.h task.x task.a true →
    ∀ hi, Stretch level task.x (seedAt level.s task.u) hi (level.s.Q/2) →
      task.u ≤ hi → seedAt level.s task.u+(lead level.s:Time)*level.s.high ≤ hi → hi ≤ task.v →
      ∃ n cut t base, Agenda level task.x (seedAt level.s task.u) hi n cut ∧
        soon goal level task t ∧ Preserve.Ready goal level task base ∧
        ∀ d, Eligible goal level task hi cut t n d

end Spool

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
