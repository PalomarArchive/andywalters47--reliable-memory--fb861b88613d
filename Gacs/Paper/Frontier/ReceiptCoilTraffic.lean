module

public import Gacs.Paper.Frontier.ReceiptCoilPair

/-! §18.1. Acknowledgment, priority and actual movement with an intervening nonmember. -/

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
variable {s : Level} {r : Line} {f : Live.Field} {i h y : ℤ} {c : Ten.Input Card}
  {p b : Token} {x : Lane}
local notation "l" => r.land s i
local notation "q" => r.q s
local notation "k" => r.k
local notation "markAt" => r.parcel s l
variable (v : Channel.Window r s x i c f)
include v
theorem coastEq (rear : Joint r.L q (i-1) x) (fore : Joint r.L q i x) :
    Drain.carrying s k l c f = write r s l (coast q x i) := by
  rw [coast]
  cases m : x i with
  | none =>
    have clear : c.center.mail k l f = none := v.center.trans (by rw [m];rfl)
    have blank (d : Bool) : Live.before .guarded c.center.here k l none d = true := rfl
    simp only [Drain.carrying,Live.move,clear,v.readyAt,Live.ordered,blank,Bool.and_true,Bool.true_or,
      Bool.not_true,Bool.false_eq_true,↓reduceIte]
    by_cases y : Drain.ready q i x
    · rw [decide_eq_true y,ite_eq_left rfl,ite_eq_left y,←v.inbound]
      cases (Live.incoming s c k l f).letter <;> rfl
    rw [decide_eq_false y,ite_eq_right y];rfl
  | some a =>
    have prev : c.center.mail k l f = some (markAt a) :=
      v.center.trans (by rw [m];rfl)
    obtain ⟨ord,back⟩ := pairChecks v rear fore m
    simp only [Drain.carrying,Live.move,prev,v.readyAt,ord,back,v.previousTag m,
      decide_eq_true (v.scope m).coming,v.nextTag m,v.terminal m,
      Bool.and_true,Bool.not_true,Bool.false_eq_true,↓reduceIte]
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_iff]
    split
    · rw [←v.inbound]
      cases (Live.incoming s c k l f).letter <;> rfl
    rfl

variable (rear : Joint r.L (r.q s) (i-1) x) (fore : Joint r.L (r.q s) i x)
include rear fore
theorem carryingRead :
    (Drain.carrying s k l c f).map (r.read s) = coast q x i := by
  rw [coastEq v rear fore]
  cases h : coast q x i with
  | none => rfl
  | some a =>
    have y : Mail.within s (r.raw a).home := by
      unfold coast at h
      cases old : x i <;> rw [old] at h <;> dsimp only at h <;> split at h
      · exact v.toRange.home h
      · contradiction
      · exact v.toRange.home h
      cases Option.some.inj h
      exact v.toRange.home old
    exact congrArg some (readInk y)

theorem traffic :
    let y := (Live.sent s .guarded c k l f).map (r.read s)
    y = coast q x i ∨ Posting q i x y ∨ Respite q i x y := by
  dsimp only
  have mv := carryingRead v rear fore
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
    have ink : Live.issued c.center.here f = r.parcel s false a := by
      unfold Line.parcel Line.raw Drain.packet Mail.mark Live.issued
      dsimp only [a];rw [issue];rfl
    refine ⟨m,before,a,?_,rfl⟩
    rw [fired,ink]
    exact congrArg some (readInk (p:=a) (r:=r) slot)
  | some a =>
    have here : c.center.mail k false f = some (r.parcel s false a) := stored.trans (by rw [m];rfl)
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
      have same : (some (r.parcel s false a)).map (r.read s) = some a :=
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


end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
