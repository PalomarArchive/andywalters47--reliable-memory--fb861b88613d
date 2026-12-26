module

public import Gacs.Paper.Frontier.ReceiptChannelTrigger
public import Gacs.Paper.Uniform.LiveDispatch

/-! VERIFIER #4309. Positive revised extended receipt pins, private candidate. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen Stage Stage.Ballot
open Live.Mail Live.Mail.Drain ClearLine
namespace Coil
open Channel hiding hollow
set_option maxRecDepth 3200
def straight (s : Level) (mode : Reading) (i : Ten.Input Card) (k land : Bool) (f : Live.Field) : Mutation :=
  let p := i.center.mail k land f
  let x := i.center.here
  let r := incoming s i k land f
  let free := Live.before mode x k land r.letter k && match p with
    | none => true
    | some a => ack s i k land f a || ((mode == .literal || land) && decide (x.addr = a.target))
  if !(Live.before mode x k land p k && (ordered k p (forward s i k land f) || nextReceipt s mode i k land f)) then .clear
  else if free && Live.before mode x k land p (!k) && (ordered (!k) p r.letter || oldReceipt mode i k land f) then
    match r.letter with
    | some a => .move a r.bank
    | none => .clear
  else .keep


/-- §18.1, exact From/To wrap between consecutive full-size sends on an
unmarked one-arm relay. Nonmember only. Never changes the posting gate. -/
def wrap (s : Level) (md : Reading) (x : Face) (k : Bool) (a b : Live.Letter) :=
  let atHome (d : Bool) (v : Live.Letter) :=
    v.any fun z => !z.adj && z.origin == (Live.endAddr s d).toNat &&
      z.target == (Live.endAddr s d).toNat
  md == .guarded && !x.member && atHome k a && atHome (!k) b

/-- Frontier.commonLatch through the literal §18 rule. The previous
Channel.Upgrade preserved every nonterminal pair. The projected release in
RelayHole and staggered loss in RelayTrial make its no-wrap restriction unsafe
for a repeated extended transmission. Preserve that interface off this exact
relay pair, and compile to the same action-depth bound. No local assumptions. -/
def GateTarget : Prop :=
  (∀ s mode (c : Ten.Input Card) k l f,
    let t := c.center.mail k l f
    (wrap s mode c.center.here k t (Live.forward s c k l f) = false ∧
      wrap s mode c.center.here (!k) t (Live.incoming s c k l f).letter = false) →
    Live.move s mode c k l f = straight s mode c k l f) ∧
  (∀ m md k l f, Nonempty (Action m 114 (fun x => Live.move x.s md (pre x) k l f)))

open Spool.Mark
abbrev Mark := Spool.Mark
def inside (d q i : ℤ) := d ≤ i ∧ i+1 < 2*q
def legal (d q i : ℤ) : Mark → Prop
  | hollow h => d ≤ h ∧ h ≤ i ∧ h < q ∧ (q ≤ i+1 → h=q-1)
  | ink p => d ≤ p.home ∧ Scope q i p

/-- At the leading edge the member can restart only after seeing a blank
or an actual terminal. Inside the arm, the relay may meet the previous tail. -/
def fits (d q i : ℤ) : Mark → Mark → Prop
  | hollow h, hollow m => h=m ∨ (i+1<q ∧ h=i ∧ m=i+1)
  | hollow h, ink b =>
    (i+1<q ∧ (b.home=h+1 ∨ (h=i ∧ b.home=d))) ∨
    (q ≤ i+1 ∧ h=q-1 ∧ b.home=max d (i+1-q))
  | ink a, hollow m => a.home=m
  | ink a, ink b => a=b ∨ b.home=a.home+1 ∨
    (a.home=q-1 ∧ b.home=max d (i+1-q) ∧ (q ≤ i ∨ b.home+q=i+1))

def rowOK (d q : ℤ) (z : ℤ → Mark) :=
  (∀ i, d ≤ i → i+1 < 2*q → legal d q i (z i)) ∧
  (∀ i, d ≤ i → i+2 < 2*q → fits d q i (z i) (z (i+1)))

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
  {δ : ℝ} (j : Stage a.design δ) (r : Line) (f : Live.Field) (lo hi : Time)

def Entry :=
  ∃ z, rowOK r.L (r.q j.s) z ∧ ∀ t ∈ Set.Icc lo hi,
    t=lo ∨ (lo≠0 ∧ t<lo+j.s.high) →
      Valid a j r f t ∧ ∀ i, inside r.L (r.q j.s) i → Channel.row a j r f t i = Spool.cell (z i)

/-- At the leading member only, at an active nonfinal acknowledgement on
a blank rear, the guard against stale observations has not yet expired. -/
def Price :=
  let i := r.q j.s - 1
  let h := r.site i
  ∀ u t, lo ≤ u → t ≤ hi → PhysicalRead j.A h u t →
    ∀ p : Token, Channel.row a j r f u i = some p → p.home ≠ r.L →
      Channel.row a j r f u (i-1) = none → Channel.row a j r f u (i+1) = some p →
        ageAt j h u < j.s.growing ∧ ageAt j h u ≤ p.time+2*j.s.Q ∧ p.time ≤ ageAt j h u+2*j.s.Q

/-- §§18,19.4,20.7 → Frontier.commonLatch. In the extended branch the
old Channel.Target asked for noncyclic order on all later reads. The old wave
can still be crossing a long extension while the new leading stamp is already
on the arm. Use the actual overlap instead, paying for delayed blockers.

Five inputs. Physical Route, Entry (including a compatible previous dwell
or a quiet entry), age Price, Fresh launch and room in physical time. No
future order, arrival, special phase, or reader outcome. For the field, actual
launch dates and phases on the clear route, provenance for the single-bit
operands, active renewal or actual silence, listening and a compatible common
observation remain. This pin is conditional on installing the tested cyclic
comparison. No power is added to an old read. -/
def CarryTarget : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) (r : Line) (f : Live.Field) (lo hi w : Time) (p : Token),
    Channel.Route a j r f lo hi → Entry a j r f lo hi → Price a j r f lo hi →
    Fresh a j r f w p →
    lo+j.s.high ≤ w ∧ w+62*((r.q j.s).toNat:Time)*j.s.high ≤ hi →
    let i := r.q j.s+p.home
    ∃ u t, w < u ∧ PhysicalRead j.A (r.site i) u t ∧
      t ≤ w+62*((r.q j.s).toNat:Time)*j.s.high ∧
      Live.addressed j.s .guarded (sight a j (r.site i) u) r.k f =
        some (r.parcel j.s true p,some (!r.k),Live.track r.k (r.land j.s (i-1)) f)

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
