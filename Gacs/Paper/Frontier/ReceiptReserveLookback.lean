module

public import Gacs.Paper.Frontier.ReceiptReservePrice
public import Gacs.Paper.Frontier.ReceiptReserveRenew

/-! §19.4. At the installed budget any local guarded closing read has 200 Q ages of preceding thawed service, enough for two whole delivery bounds and one intervening clock rise. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section
variable {both : Bool}

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot
open Loading
namespace Reserve
variable {D : Design} {δ : ℝ} {j : Stage D δ} {o x : ℤ}
  {pivot i n m : ℕ} {w u v t lo hi : Time} {d : Bool}

def middle (s : Level) (base : Time) := base+6570*(s.Q:Time)*s.high
def nextBase (s : Level) (base : Time) := middle s base + 2000*(s.Q:Time)*s.high
def finishAt (s : Level) (base : Time) := middle s (nextBase s base)

theorem span (s : Level) (base : Time) :
    finishAt s base = base+((15140*s.Q:ℕ):Time)*s.high := by
  unfold finishAt nextBase middle
  push_cast;ring

theorem phases (s : Level) (base : Time) :
    base ≤ middle s base ∧ middle s base ≤ nextBase s base ∧
      nextBase s base ≤ finishAt s base := ⟨le_self_add,le_self_add,le_self_add⟩

structure Window (j : Stage D δ) (o : ℤ) (lo : Time) (i : ℕ) (base stop : Time) : Prop where
  warm : EarlyStrip.margin j lo + j.s.high ≤ base
  time : finishAt j.s base < stop
  age : heightAt j o i base + 200*j.s.Q = heightAt j o i stop
  recent : heightAt j o i stop < heightAt j o i base + Live.quiet j.s
  armed : 1024 ≤ j.s.plan.K → 4*j.s.Q+5642 < heightAt j o i base


open Caller.Field Loading.Post
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
variable (b : ReceiverSpan j o lo hi pivot both) (on : i < j.s.Q)

include b on

theorem budgetAt (paid : 1024 ≤ j.s.plan.K)
    (last : Post.Read j o lo hi i w u t) (late : Live.margin j.s ≤ heightAt j o i w) :
    ∃ base, Window j o lo i base w := by
  let n := heightAt j o i w
  have threshold : 1024*j.s.Q ≤ n :=
    (Nat.mul_le_mul_right _ paid).trans late
  have stop := last.before.le.trans last.endAt
  have early : n < j.s.compute :=
    lt_of_eq_of_lt (congrArg (fun z => (j.A.F z).age.val) last.held).symm last.early
  have enough : 400000000 ≤ j.s.Q :=
    b.room.trans (Nat.le_of_dvd (by have := (stages j.s).1;omega)
      (dvd_pow_self _ (by omega : j.s.n+2 ≠ 0)))
  let lower := n-200*j.s.Q
  have eq : lower+200*j.s.Q = n := Nat.sub_add_cancel (by omega)
  obtain ⟨base,v,call,date,_⟩ := timed a j b on
    (show heightAt j o i lo < lower by have := b.small on; have m := b.modest on; change _ ≤ Live.margin j.s+_ at m;omega) (by omega)
  have warm : EarlyStrip.margin j lo + j.s.high ≤ base := by
    by_contra! short
    have length : base ≤ lo+(↑(2821:ℕ):Time)*j.s.high := by
      refine short.le.trans (le_of_eq ?_)
      unfold EarlyStrip.margin;push_cast;ring
    have := b.drift on le_rfl call.start (call.before.le.trans call.endAt) length
    have := b.small on; have m := b.modest on; change _ ≤ Live.margin j.s+_ at m
    omega
  have thaw := le_self_add.trans warm
  have before : base < w := by
    by_contra! order
    have := noOvershoot a j b on last.start (call.before.le.trans call.endAt) order date.le (by omega)
    change n ≤ lower at this
    omega
  refine ⟨base,warm,?_,by rw [date];exact eq,?_,fun _ => by rw [date]; omega⟩
  · by_contra! short
    rw [span] at short
    have p : 264*n ≤ 264*heightAt j o i base + 3*(15140*j.s.Q)+266 :=
      pay b on thaw before.le stop short
    omega
  · have q := Nat.mul_le_mul_right j.s.Q paid
    rw [date]
    change n < lower + j.s.plan.K * j.s.Q / 4
    omega

theorem lookback (paid : 1024 ≤ j.s.plan.K)
    (last : Post.closingRead j o lo hi i w u t) :
    ∃ base, Window j o lo i base w :=
  budgetAt a j b on paid last.1 (stampedBounds last.2.2).1

end Reserve

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime


