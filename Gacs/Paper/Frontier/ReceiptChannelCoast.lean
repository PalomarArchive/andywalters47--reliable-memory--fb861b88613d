module

public import Gacs.Paper.Frontier.ReceiptChannelTags

/-! §18.1. Completion uses the actual receiving address even if the stamp has Adj=false. Check every nonterminal pair in both orientations. -/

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
local notation "markAt" => r.parcel s l

theorem completed (m : x (i+1) = some p) (eq : i+1 = q + p.home) :
    nextReceipt s .guarded c k l f = true := by
  have someNext : x (i+1) ≠ none := by rw [m]; simp
  have leg := lastHalf r s (i:=i+1) (by have := v.lower m; omega)
  have h : (c.side k).here.addr = ((markAt p).target:ℤ) := by
    rw [v.nextAddr someNext,truth v.toRange m,spot,leg,ite_eq_left rfl,Mail.unique]
    omega
  unfold nextReceipt
  rw [←facing,v.ahead,m,v.face someNext,leg]
  unfold Line.across
  cases l <;> cases r.touches <;> change decide ((c.side k).here.addr = ((markAt p).target:ℤ)) = true <;>
    exact decide_eq_true h

theorem completedHere (m : x i = some p) (eq : i = q + p.home) :
    oldReceipt .guarded c k l f = true := by
  have leg := lastHalf r s (i:=i) (by have := v.lower m;omega)
  have h : c.center.here.addr = ((markAt p).target:ℤ) := by
    rw [v.pos,truth v.toRange m,spot,leg,ite_eq_left rfl,Mail.unique]
    omega
  unfold oldReceipt
  rw [v.center,m,leg]
  exact decide_eq_true h

theorem compareOld (rear : joinedRow q x (i-1)) (fore : joinedRow q x i)
    (m : x i = some p) :
    (Live.ordered k (some (markAt p)) (Live.forward s c k l f) ||
      nextReceipt s .guarded c k l f) = true ∧
    (Live.ordered (!k) (some (markAt p)) (Live.incoming s c k l f).letter ||
      oldReceipt .guarded c k l f) = true := by
  rw [v.ahead,v.inbound]
  constructor
  · cases n : x (i+1) with
    | none => rfl
    | some a =>
      rcases fore _ _ m n with pair|done
      · rw [Bool.or_eq_true]; left
        have := pair.range
        exact (Live.Mail.compare k false false (fun _ => (p.time,p.bit)) (fun _ => (a.time,a.bit))
          (v.toRange.home m) (v.toRange.home n) (by dsimp [Line.raw];omega)).1
      rw [Bool.or_eq_true]; exact (.inr (v.completed n done))
  cases n : x (i-1) with
  | none => rfl
  | some a =>
    rcases rear a p n (by simpa only [sub_add_cancel] using m) with pair|done
    · rw [Bool.or_eq_true]; left
      have := pair.range
      exact (Live.Mail.compare k false false (fun _ => (a.time,a.bit)) (fun _ => (p.time,p.bit))
        (v.toRange.home n) (v.toRange.home m) (by dsimp [Line.raw];omega)).2
    rw [Bool.or_eq_true]; exact (.inr (v.completedHere m (by simpa using done)))

theorem coastEq (rear : joinedRow q x (i-1)) (fore : joinedRow q x i) :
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
    obtain ⟨ord,back⟩ := v.compareOld rear fore m
    simp only [Drain.carrying,Live.move,prev,v.readyAt,ord,back,Bool.true_or,v.previousTag m,
      decide_eq_true (v.scope m).coming,v.nextTag m,v.terminal m,
      Bool.and_true,Bool.not_true,Bool.false_eq_true,↓reduceIte]
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_iff]
    split
    · rw [←v.inbound]
      cases (Live.incoming s c k l f).letter <;> rfl
    rfl
end Window

end Channel

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
