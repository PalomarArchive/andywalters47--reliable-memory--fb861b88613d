module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.ReceiptTerminalShown
public import Gacs.Paper.Frontier.ReceiptRestartPin

/-! §18.1–20.7. Positive pin on physical mail dates, VERIFIER #4289. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access Live.Parity Live.Parity.Height
open Fourteen Fifteen Seventeen Stage Stage.Ballot Stage.Pending
open Loading Loading.Post Caller.Field ClearLine Reserve Reserve.Mouth

namespace Freshness
set_option maxRecDepth 3000

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
  {δ : ℝ} (j : Stage a.design δ)

/-- 2545Q through early stamp replacement, 2000Q for a rise, 2530Q
for a licensed opening and two Q for delivery, with slack. No change
to the receiver period. -/
def settledBy (s : Level) (u : Time) := u+7090*(s.Q:Time)*s.high

/-- Only the leg and direction of each initially occupied register.
No restriction on its time field or the correspondence of its addresses. -/
def Facing (src dst : ℕ → ℤ) (k : Bool) (f : Live.Field) (v : Time) :=
  ∀ i, ClearLine.within j.s i →
    let x := ClearLine.physical j.s src dst i
    ∀ z, box a j (j.h x v) k (land j.s i) f = some z →
      z.adj = land j.s i ∧ Mail.place j.s k z.target ≤ i ∧
      i ≤ (j.s.Q:ℤ)+Mail.place j.s k z.target

def Prior (o : ℤ) (k : Bool) (f : Live.Field) (lo hi : Time) :=
  let src := indices a j (Post.body j o (!k)) k
  let dst := indices a j o k
  (∀ v ∈ Set.Icc lo hi, v < lo+j.s.high → Facing a j src dst k f v) ∧
  Landing.TransitOrder a j src dst k f lo hi

structure Passage (o : ℤ) (lo : Time) (k : Bool) (n : ℕ)
    (start finish : Time) (head : ℕ) (beginAt anchor cut : Time) (ink : Ribbon.Ink) : Prop where
  path : Corridor a j o k start finish head (settledBy j.s beginAt) cut
  warm : EarlyStrip.margin j start ≤ beginAt
  rim : ∀ t ∈ Set.Icc beginAt (settledBy j.s beginAt), Post.shutEnd j (Post.body j o (!k)) (!k) t
  tail : ∀ t ∈ Set.Icc beginAt (settledBy j.s beginAt), Post.shutEnd j o k t
  first : lo + 2*j.s.high ≤ beginAt
  entered : settledBy j.s beginAt + j.s.high ≤ anchor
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

def Supports (l : Log level.s level.L.S) :=
  ∀ i, First level l i → ∀ hi, Stretch level task.x (seedAt level.s task.u) hi (level.s.Q/2) →
    task.u ≤ hi → seedAt level.s task.u+(lead level.s:Time)*level.s.high ≤ hi → hi ≤ task.v →
    ∃ n cut base, Agenda level task.x (seedAt level.s task.u) hi n cut ∧
      Preserve.Ready goal level task base ∧ ∀ d, Eligible goal level task hi cut (l.msg i).time n d

/-- Clear branch of Frontier.frozenClear. Landing.clearPorts proved the
corresponding result with an old-date inequality. This pin removes that
inequality even for arbitrarily future-valued old stamps. It asks for 7090QH
of actual contact before the one-dwell input, plus two
ordinary prehistory dwells on the receiver. No switch, letter date, renewed
marker, delivery, matched stamp, future success or lockstep is assumed.

Frontier.receipts provides the log. Channels still needs span, body, empty,
frequent, reads, early, routes. The remaining bridge is startBirth and Supports:
agenda and initial listening off the two exceptions, real silence and hidden
letter or the actual matched donor at the first agreed date, live adjacency and
control listening, the strips, warm-up, prompt service, rims, directional
placement and observed nonterminal order, age and stable donor input bounds in
Passage. The struck branch frozenIsland remains separate. The only new action is the bounded leading hold. -/
def DateTarget : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val) (e : j.Task)
    (_gate : Twenty.guarded j.r j.h e.x e.a true) (l : Log j.s j.L.S),
    e.clearWork → j.startBirth → Channels j e l → Supports g j e l →
    ∀ i, First j l i → ∀ hi, Stretch j e.x (seedAt j.s e.u) hi (j.s.Q/2) →
      e.u ≤ hi → seedAt j.s e.u+(lead j.s:Time)*j.s.high ≤ hi → hi ≤ e.v →
      j.sees (atMachine (Ribbon.receiver305 g) j e.x (seedAt j.s e.u) hi) =
      j.sees (intended j e (l.msg i))

/-- Price the same warm restart at the single-reservation rate. The
installed 1024Q receiver reserve must pay the two runs and a clock rise at
the old 200Q age deficit. A second full expiry in every run would exceed
that allowance. The 5000Q+1 result is retained as an earlier, weaker bound.
The previous 2060Q warm-up is replaced for the bounded hold. All inputs to
Frontier.frozenClear, including nonterminal order, remain as above. -/
def PaidRestart : Prop :=
  ∀ {s : Level} {S D : Type} {A : Scene s S D} {lo hi w : Time}
    {axis : ℤ → ℤ} {takeAt : ℤ → S → Option Live.Mail.Drain.Token} {q : ℤ},
    Service A axis takeAt lo hi q → Enabled A axis takeAt lo hi q →
    Charges A axis takeAt lo hi q → 2 ≤ q → lo+A.M.P.upper ≤ w →
    w+2530*(q.toNat:Time)*A.M.P.upper+A.M.P.upper ≤ hi →
    ∃ u t, lo ≤ u ∧ w < u+A.M.P.upper ∧ w < t ∧
      t ≤ w+2530*(q.toNat:Time)*A.M.P.upper+A.M.P.upper ∧
      PhysicalRead A (axis (q-1)) u t ∧ lane A axis takeAt u (q-1) = none ∧
      ∃ p, lane A axis takeAt t (q-1) = some p ∧ p.home = q-1

def ReceiverTarget : Prop := Reserved.RestartTarget ∧ PaidRestart ∧ DateTarget

end Freshness

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
