module

public import Gacs.Paper.Frontier.ReceiptSpoolRead
public import Gacs.Paper.Uniform.LiveReceiptGate

/-! §18.1–4. VERIFIER #4309, extension carrier and terminal test on the common-latch path. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen Stage Stage.Ballot
open Live.Mail Live.Mail.Drain ClearLine
namespace Channel
set_option maxRecDepth 3200
/-- Off the separately checked nonmember cyclic pair. §18/19.3, replacement of the *terminal clause only* of Landing.Preserved.
The earlier test required true Adj at an already finished Toaddr. That excludes
non-touching paths by construction. An empty marker is not a receipt. At a
crossing the peer must still be an actual receiving lane. The two order tests
and duplicate and literal behavior off this exception are retained. -/
def Compatible : Prop :=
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
      Live.move s mode i k l f = Landing.previous s mode i k l f

/-- Frontier.commonLatch, same executable literal costs, no added hypothesis.
These are already public interfaces of the candidate, to be rechecked in isolation. -/
def Upgrade : Prop :=
  Compatible ∧
  (∀ m k (f : Edge → Bool), Nonempty (Flag m 84 (fun x => f (Access.leg k x)))) ∧
  (∀ m md k l f,
    Nonempty (Flag m 96 (fun x => nextReceipt x.s md (pre x) k l f)) ∧
    Nonempty (Flag m 96 (fun x => oldReceipt md (pre x) k l f)))

/-- Flatten an oriented one-arm route. Latitude L belongs to the sender's
side of the seam when outbound, to the receiver otherwise. The L empty
indices on the left are proof coordinates only and never read by the rule. -/
structure Line where
  L : ℕ
  outbound : Bool
  k : Bool
  site : ℤ → ℤ

namespace Line
variable (r : Line)
def q (s : Level) : ℤ := s.Q + (r.L:ℤ)
def seam (s : Level) : ℤ := r.q s + if r.outbound then (r.L:ℤ) else 0
def land (s : Level) (i : ℤ) := decide (r.seam s ≤ i)
def loc (s : Level) (i : ℤ) := i - r.L - if r.land s i then r.q s else 0
def inside (s : Level) (i : ℤ) := (r.L:ℤ) ≤ i ∧ i < 2*r.q s
def role (s : Level) (i : ℤ) := i < r.q s ∨ r.q s + r.L ≤ i
def raw (p : Token) : Token := {p with home := p.home - r.L}
/-- At L=0 outbound is redundant for placement. It now distinguishes
actual touching from mere visibility across the last gap. -/
def touches := decide (r.L = 0) && r.outbound
def across := if r.touches then Edge.touching else Edge.extended
def parcel (s : Level) (landed : Bool) (p : Token) :=
  Drain.packet s r.k (landed && r.touches) (r.raw p)
def atArrival (a : Live.Stamp) := {a with adj := r.touches}
def ink (s : Level) (p : Token) := Drain.packet s r.k false (r.raw p)
def read (s : Level) (z : Live.Stamp) : Token :=
  ⟨Mail.place s r.k z.target + r.L,z.posted,z.flag⟩
end Line

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
  {δ : ℝ} (j : Stage a.design δ) (r : Line) (f : Live.Field)

def tap (i : ℤ) (z : j.L.S) :=
  if r.inside j.s i then
    (box a j z r.k (r.land j.s i) f).map (r.read j.s)
  else none
def row (t : Time) : Lane := ClearLine.lane j.A r.site (tap a j r f) t

/-- Only physical survey data. Interior hops are genuine adjacent ports. A
seam with no arms records the actual adjacency bit on the crossing. The old caller sees
the stipulated live address and bank, not an offered or delivered message. -/
structure Peer (u : Time) (i : ℤ) (d : Bool) (h : ℤ) : Prop where
  live : ((sight a j (r.site i) u).side d).here.live = true
  whereAt : ((sight a j (r.site i) u).side d).here.addr =
    Mail.place j.s r.k (r.loc j.s h)
  rack : ((sight a j (r.site i) u).side d).mail = box a j (j.h (r.site h) u)
  internal : r.land j.s i = r.land j.s h → (sight a j (r.site i) u).adjacent d = true
  external : r.land j.s i ≠ r.land j.s h → r.L = 0 →
    (sight a j (r.site i) u).adjacent d = r.touches

structure Survey (lo hi : Time) : Prop where
  size : r.L ≤ j.s.Q
  live : ∀ i, r.inside j.s i → ∀ t ∈ Set.Icc lo hi,
    (j.cell (j.h (r.site i) t)).2.kind.live
  member : ∀ i, r.inside j.s i → ∀ t ∈ Set.Icc lo hi,
    ((j.cell (j.h (r.site i) t)).2.kind = .member ↔ r.role j.s i)
  address : ∀ i, r.inside j.s i → ∀ t ∈ Set.Icc lo hi,
    addr a j (r.site i) t = Mail.place j.s r.k (r.loc j.s i)
  tests : ∀ i, r.inside j.s i → ∀ t ∈ Set.Icc lo hi, guard j.M j.h (r.site i) t true
  prev : ∀ i, r.inside j.s i → ∀ u ∈ Set.Icc lo hi, (r.L:ℤ) < i →
    Peer a j r u i (!r.k) (i-1)
  after : ∀ i, r.inside j.s i → ∀ u ∈ Set.Icc lo hi, i+1 < 2*r.q j.s →
    Peer a j r u i r.k (i+1)
  back : ∀ u ∈ Set.Icc lo hi,
    (incoming j.s (sight a j (r.site r.L) u) r.k false f).letter = none
  front : ∀ u ∈ Set.Icc lo hi,
    forward j.s (sight a j (r.site (2*r.q j.s-1)) u) r.k true f = none

/-- A strictly past prefix licenses each step from the two possible old
sources. It has no premise that a future call is already reliable. -/
def Permit (lo hi : Time) : Prop :=
  ∀ i, (r.L:ℤ) ≤ i → i < r.q j.s →
    ∀ u t, lo ≤ u → t ≤ hi → PhysicalRead j.A (r.site i) u t →
    ∀ y, (r.L:ℤ) ≤ y → y < r.q j.s →
    ∀ p, Channel.row a j r f u y = some p →
      ageAt j (r.site i) u ≤ p.time + 2*j.s.Q ∧ p.time ≤ ageAt j (r.site i) u + 2*j.s.Q

structure Route (lo hi : Time) : Prop extends Survey a j r f lo hi where
  credit : f = .age → Permit a j r f lo hi

instance {lo hi : Time} : Coe (Route a j r f lo hi) (Survey a j r f lo hi) :=
  ⟨Route.toSurvey⟩

theorem Survey.before {lo hi t : Time}
    (path : Survey a j r f lo hi) (last : t ≤ hi) : Survey a j r f lo t := by
  have incl {w : Time} (d : w ∈ Set.Icc lo t) : w ∈ Set.Icc lo hi :=
    ⟨d.1,d.2.trans last⟩
  exact ⟨path.size,fun i on z day => path.live i on _ (incl day),
    fun i on z day => path.member i on _ (incl day),
    fun i on z day => path.address i on _ (incl day),
    fun i on z day => path.tests i on _ (incl day),
    fun i on z day => path.prev i on _ (incl day),
    fun i on z day => path.after i on _ (incl day),
    fun z day => path.back _ (incl day),fun z day => path.front _ (incl day)⟩

def Valid (t : Time) :=
  ∀ i, r.inside j.s i → ∀ z, box a j (j.h (r.site i) t) r.k (r.land j.s i) f = some z →
    ∃ p : Token, (r.L:ℤ) ≤ p.home ∧ Scope (r.q j.s) i p ∧ r.parcel j.s (r.land j.s i) p = z

def Ordered (lo hi : Time) :=
  ∀ i, r.inside j.s i → ∀ u t, lo ≤ u → t ≤ hi → PhysicalRead j.A (r.site i) u t →
    joinedRow (r.q j.s) (row a j r f u) (i-1) ∧ joinedRow (r.q j.s) (row a j r f u) i

def Fresh (w : Time) (p : Token) :=
  switch j.h (r.site p.home) w ∧ row a j r f w p.home = some p ∧
  ∀ i, p.home < i → ∀ v, w < v + j.s.high → v ≤ w → row a j r f v i ≠ some p

/-- §18 → §20.7 → Frontier.commonLatch. Both travel directions, either
one-arm geometry, and a true nonadjacent read. The result is a real read
at the receiving pitch with the exact source register for its payload.
Six local antecedents include the tested geometry and age permit,
proved from the active segment in Coil.cleanSeal. Also required: scoped stamps with the observed Adj bit,
old local order, a fresh committed stamp with no ahead twin in the prior
dwell, and dated room. No assumed flow, motion, arrival or synchronization.
No use of a particular K. For commonLatch the two-sided plan still needs
these histories or silence, age coverage, label and bit provenance, listening
and a compatible observation. The arm lifetime and coherence of the supplied
histories are NOT concluded here. The previous Spool branch remains separate. -/
def Target : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) (r : Line) (f : Live.Field) (lo hi w : Time) (p : Token),
    Route a j r f lo hi → (∀ t ∈ Set.Icc lo hi, Valid a j r f t) →
    Ordered a j r f lo hi → Fresh a j r f w p →
    lo + j.s.high ≤ w ∧ w + 17 * ((r.q j.s).toNat:Time)*j.s.high ≤ hi →
    let i := r.q j.s + p.home
    ∃ u t, w < u ∧ PhysicalRead j.A (r.site i) u t ∧
      t ≤ w + 17 * ((r.q j.s).toNat:Time)*j.s.high ∧
      Live.addressed j.s .guarded (sight a j (r.site i) u) r.k f =
        some (r.parcel j.s true p,some (!r.k),Live.track r.k (r.land j.s (i-1)) f)

end Channel

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
