module

public import Gacs.Paper.Frontier.MarchRise
public import Gacs.Paper.Uniform.LiveDispatch

/-! §18.4. Physical sender lease, positive pin for VERIFIER #4289. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access Template
open Fourteen Fifteen Seventeen Stage
namespace Reserved

/-- The previous guarded release with a blank rear and a clear or terminal
front. Order/GapFixed showed a second launch during an interior hole. -/
def base (s : Level) (mode : Reading) (i : Ten.Input Card) (k : Bool) (f : Live.Field) : Option Mutation :=
  let x := i.center.here
  if !x.member || decide (s.growing ≤ x.age) || (mode == .literal && f == .pay) then none
  else match i.center.mail k false f with
  | none =>
    if (x.addr == Live.endAddr s k && turnFree s mode i k f) ||
        (forward s i k false f).any (fun q => (q.target:ℤ) == x.addr + dir k)
      then some (.post (Live.issued x f)) else none
  | some z =>
    if x.addr == (z.origin:ℤ) && x.addr == Live.endAddr s (!k) && ack s i k false f z then
      some .clear
    else none

def Hold : Prop :=
  ∀ (s : Level) (i : Ten.Input Card) (k : Bool) (f : Live.Field) (z : Live.Stamp),
    i.center.here.member = true → i.center.here.age < s.growing →
    i.center.here.addr = Live.endAddr s k →
    i.center.mail k false f = some z → (z.target:ℤ) ≠ Live.endAddr s (!k) →
    (incoming s i k false f).letter = none → ack s i k false f z = true →
    i.center.here.age ≤ z.posted+2*s.Q → z.posted ≤ i.center.here.age+2*s.Q →
    Live.edit s .guarded i k false f = .keep

def Outside : Prop :=
  ∀ (s : Level) (md : Reading) (i : Ten.Input Card) (k : Bool) (f : Live.Field),
    md = .literal ∨ i.center.here.addr ≠ Live.endAddr s k ∨
    (incoming s i k false f).letter ≠ none ∨
    (∀ z, i.center.mail k false f = some z →
      (z.target:ℤ) = Live.endAddr s (!k) ∨ ack s i k false f z ≠ true ∨
      z.posted+2*s.Q < i.center.here.age ∨ i.center.here.age+2*s.Q < z.posted) →
    Live.post s md i k f = base s md i k f

/-- A reservation by any *one* date, even a future one, must release to the
ordinary action on the later physical read. No common phase or assumed rise.
The pre-reserve bound at the first reading is the one in MarchRise. -/
def Timed : Prop :=
  ∀ {p : Design} {e : ℝ} {j : Stage p e} {o : ℤ} {a b w t : Time} {i n : ℕ},
    j.BodyStrip o a b i → n < j.s.Q → EarlyStrip.margin j a ≤ w →
    (stateRow j.r j.h o w n).age.val ≤ Gap15.stopAt j.s →
    w+2450*(j.s.Q:Time)*j.s.high ≤ t → t ≤ b →
    ∀ (k : Bool) (f : Live.Field) (z : Live.Stamp) (x y : Ten.Input Card),
    x.center.here.age = (stateRow j.r j.h o w n).age.val →
    y.center.here.age = (stateRow j.r j.h o t n).age.val →
    reserveHead j.s .guarded x k f z = true → y.center.mail k false f = some z →
    Live.post j.s .guarded y k f = base j.s .guarded y k f

/-- §18.4 → Frontier.frozenClear. Successor to OrderTarget on the isolated
guard. Keep an acknowledged nonfinal head through a blank rear while fresh.
The old 17Q+1 opening price is not asserted for a stale occupied head.
This first obligation prices a single such reservation and checks the real
action depth. Still required are a bound across successive reservations,
transport through nonempty rears, renewal, and the physical common receipt.
The receipt log and Channels (span, body, empty, frequent, reads, early,
routes), startBirth and the inputs of Freshness.Supports remain. These are
a common agenda, listening off the allowed exceptions, and on each side
silence and invisibility or the matched donor at the first agreed date,
adjacency and listening, strips, service, sufficient warm contact including
two prior receiver dwells, rims, placement, nonterminal order, ages and
storage. The old 2060QH allowance for warm contact is under review.
This does not supply frozenIsland. -/
def LeaseTarget : Prop :=
  Hold ∧ Outside ∧ Timed ∧
  ∀ (m : ℕ) (md : Reading) (k : Bool) (f : Live.Field),
    Nonempty (Action m 120 (fun x => Live.edit x.s md (pre x) k false f))

end Reserved

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

