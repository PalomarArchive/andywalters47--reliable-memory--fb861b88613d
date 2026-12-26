module

public import Gacs.Paper.Frontier.ReceiptReserveLookback
public import Gacs.Paper.Frontier.ReceiptReverseBoth

/-! §18.2. Each offer identifies the actual addressed old physical read, a preceding source observation and the true side of travel. The recipient and source use the same unreflected site index. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot
open Loading
namespace Reserve
variable {D : Design} {δ : ℝ} {j : Stage D δ} {o x : ℤ}
  {pivot i n m : ℕ} {w u v t lo hi : Time} {d : Bool}

open Caller.Field Loading.Post
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
variable (b : Stretch j o lo hi pivot) (on : i < j.s.Q)

open ClearLine Caller.Field
variable {k : Bool} {f : Live.Field} {base stop edge start finish : Time} {n : ℕ}
local notation "Donor" => indices a j (Post.body j o (!k)) k
local notation "Host" => indices a j o k

structure Taken (j : Stage a.design δ) (o : ℤ) (lo hi : Time) (i : ℕ) (k : Bool)
    (f : Live.Field) (q u t : Time) (m : ℕ) : Prop where
  sent : q < u
  origin : (sight a j (point j (Post.body j o (!k)) i) q).center.here =
    Live.face (j.cell (j.h (point j (Post.body j o (!k)) i) q)).2
      (Caller.bank a.frame j.n (j.h (point j (Post.body j o (!k)) i) q)).fresh
  read : Post.Read j o lo hi i u u t
  label : Live.addressed j.s .guarded (sight a j (point j o i) u) k f =
    some (stamped .touching
      (Live.issued (sight a j (point j (Post.body j o (!k)) i) q).center.here f),
      some (!k), m)

theorem Taken.report {q : Time} {m : ℕ} (hit : Taken a j o lo hi i k .age q u t m) :
    Delivery j o lo hi i (!k) u t (heightAt j (Post.body j o (!k)) i q) := by
  refine ⟨hit.read,?_,?_⟩
  · change (Live.arrival j.s .guarded (sight a j (point j o i) u) (!k)).age = _
    simp only [Live.arrival,Bool.not_not,hit.label,Option.map_some]
    rw [hit.origin];rfl
  change (Live.arrival j.s .guarded (sight a j (point j o i) u) (!k)).adj = _
  simp only [Live.arrival,Bool.not_not,hit.label]
  rfl

theorem Taken.flag {q : Time} {m : ℕ} (hit : Taken a j o lo hi i k .doomed q u t m) :
    (Post.offer j.s (Post.port j o i u) (!k)).doomed =
      some (Ballot.bit j (point j (Post.body j o (!k)) i) q) := by
  change (Live.arrival j.s .guarded (sight a j (point j o i) u) (!k)).doomed = _
  simp only [Live.arrival,Bool.not_not,hit.label,Option.map_some]
  rw [hit.origin];rfl

theorem Taken.util {q : Time} {m : ℕ} (hit : Taken a j o lo hi i k .util q u t m) :
    (Post.offer j.s (Post.port j o i u) (!k)).util = some (some (!k), m) := by
  change (Live.arrival j.s .guarded (sight a j (point j o i) u) (!k)).util = _
  simp only [Live.arrival,Bool.not_not,hit.label,Option.map_some]

include b on
theorem takeOffer (within : n < j.s.Q) (index : Post.index j.s (!k) n = i)
    (fromTime : lo ≤ base) (expires : edge ≤ stop)
    (last : stop ≤ hi) (early : heightAt j o i stop < j.s.compute)
    (sender : MemberRun j.A (Donor n) base edge)
    (hit : FreshOffer a j Donor Host k f n base w edge) :
    ∃ q u t, base ≤ q ∧ t ≤ edge ∧ Taken a j o lo hi i k f q u t (portIn k f n) := by
  obtain ⟨q,u,t,d,fromSite,after,paid,received,_,tag⟩ := hit
  have past := d.2.trans after
  have start := fromTime.trans (d.1.trans past.le)
  have head := (oldRack a j fromSite (sender.live _ ⟨d.1.trans d.2.le,
    after.le.trans (received.before.le.trans paid)⟩)).2
  rw [markedPitch a j within,index] at head received
  refine ⟨q,u,t,d.1,paid,past,head,⟨start,received.before,paid.trans (expires.trans last),received,
    rfl,Post.earlier a j b on start (received.before.le.trans (paid.trans expires)) last early⟩,?_⟩
  rw [markedPitch a j within,markedPitch a j within,index] at tag
  exact tag

end Reserve

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

