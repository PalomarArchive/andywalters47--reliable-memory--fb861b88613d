module

public import Gacs.Paper.Frontier.ReceiptChannelCoast

/-! §18.1. Adjustment by L preserves the exact priority of a post, a hold and ordinary motion. A nonmember on the outgoing arm can only use ordinary motion. -/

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
variable {s : Level} {r : Line} {f : Live.Field} {i h y : ℤ} {c : Ten.Input Card}
  {p b : Token} {x : Lane}
namespace Window
variable (v : Window r s x i c f)
include v
local notation "l" => r.land s i
local notation "q" => r.q s
local notation "k" => r.k
local notation "markAt" => r.parcel s false
variable (rear : joinedRow (r.q s) x (i-1)) (fore : joinedRow (r.q s) x i)
include rear fore

theorem carryingRead :
    (Drain.carrying s k l c f).map (r.read s) = coast q x i := by
  rw [v.coastEq rear fore]
  have mov := coastTurn v.scope rear fore
  cases h : coast q x i with
  | none => rfl
  | some a =>
    have y : Mail.within s (r.raw a).home := by
      rcases mov.source a h with old|⟨old,_⟩
      · exact v.toRange.home old
      exact v.toRange.home old
    exact congrArg some (readInk y)

theorem flow : ClearLine.Flow q i x ((Live.sent s .guarded c k l f).map (r.read s)) := by
  refine ⟨v.scope,rear,fore,?_⟩
  have mv := v.carryingRead rear fore
  by_cases ground : l = false
  swap
  · left
    have yes : l = true := Bool.eq_true_of_not_eq_false ground
    rw [yes] at mv ⊢
    exact mv
  have pos : r.loc s i = i-r.L := by rw [spot,ground];rfl
  have issue : c.center.here.addr = Mail.place s k (i-r.L) := v.pos.trans (congrArg _ pos)
  have stored := v.center
  have back := v.inbound
  rw [ground] at mv stored back ⊢
  simp only [Live.sent,Live.edit,Bool.not_false,↓reduceIte]
  by_cases post : Live.post s .guarded c k f = none
  · rw [post]; exact .inl mv
  have taken : c.center.here.member = true := by
    by_contra wrong
    apply post
    simp [Live.post,Bool.eq_false_iff.mpr wrong]
  obtain ⟨slot,before⟩ := rearPlace v.inside (v.body.mp taken) ground
  rw [pos] at slot
  cases m : x i with
  | none =>
    have noneHere : c.center.mail k false f = none := stored.trans (by rw [m];rfl)
    have fired : Live.post s .guarded c k f = some (.post (Live.issued c.center.here f)) := by
      rw [Live.post,noneHere] at post ⊢
      dsimp only at post ⊢
      split_ifs at * <;> first | contradiction | rfl
    right;left
    let a : Token := ⟨i,c.center.here.age,(Live.issued c.center.here f).flag⟩
    have ink : Live.issued c.center.here f = markAt a := by
      unfold Line.parcel Line.raw Drain.packet Mail.mark Live.issued
      dsimp only [a];rw [issue];rfl
    refine ⟨m,before,a,?_,rfl⟩
    rw [fired,ink]
    exact congrArg some (readInk (p:=a) (r:=r) slot)
  | some a =>
    have here : c.center.mail k false f = some (markAt a) := stored.trans (by rw [m];rfl)
    rw [Live.post,here]
    dsimp only
    split
    · left;rw [←here];exact mv
    split
    next clear =>
      left
      simp only [Bool.and_eq_true] at clear
      have start : i-r.L = 0 := (Live.Mail.trailing s k _).mp
        (issue.symm.trans (eq_of_beq clear.1.2))
      have outside : x (i-1) = none := by
        by_contra off
        obtain ⟨b,seen⟩ := Option.ne_none_iff_exists'.mp off
        have := v.lower seen
        have := (v.scope seen).passed
        omega
      have can : Drain.ready q i x := fun _ h => by rw [outside] at h;contradiction
      have ack := clear.2
      have ahead := v.nextTag m
      rw [ground] at ahead
      rw [ahead,decide_eq_true_iff] at ack
      rw [coast,m]
      dsimp only
      rw [ite_eq_left (And.intro can (Or.inl ack)),outside];rfl
    split
    next held =>
      have same : (some (markAt a)).map (r.read s) = some a :=
        congrArg some (readInk (v.toRange.home m))
      by_cases coastNow : some a = coast q x i
      · exact .inl (same.trans coastNow)
      have head : c.center.here.addr = Live.endAddr s k := by
        simp only [Live.reserveHead,Bool.and_eq_true,beq_iff_eq] at held
        exact held.1.1.1.1.1.2
      have first : i = q-1 := by
        have := (Live.Mail.leading s k _).mp (issue.symm.trans head)
        unfold Line.q;omega
      have empty : x (i-1) = none := by
        simp only [Live.reserveHead,Bool.and_eq_true,back] at held
        have h := held.1.1.1.2
        cases e : x (i-1) with
        | none => rfl
        | some z => rw [e] at h; contradiction
      exact .inr (.inr ⟨first,empty,by rw [m];simp,same.trans m.symm,fun h => coastNow (same.symm.trans h)⟩)
    left;rw [←here];exact mv
end Window

end Channel

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
