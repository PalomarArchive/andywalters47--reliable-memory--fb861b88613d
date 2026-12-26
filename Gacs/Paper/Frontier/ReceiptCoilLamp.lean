module

public import Gacs.Paper.Frontier.ReceiptCoilTraffic

/-! §18.3. Characterize a local post from the actual travel-oriented empty site. -/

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
local notation "markAt" => r.parcel s (r.land s (i+1))
variable (v : Channel.Window r s x i c f)
include v
theorem lit (rear : Joint r.L q (i-1) x) (fore : Joint r.L q i x)
    (post : Posting q i x ((Live.sent s .guarded c k l f).map (r.read s))) :
    lamp q i x := by
  obtain ⟨blank,early,p,after,home⟩ := post
  have arm := firstHalf r s early
  have place : c.center.here.addr = Mail.place s k (i-r.L) := by
    rw [v.pos,spot,arm];rfl
  have current := v.center.trans (show write r s (r.land s i) (x i) = none by rw [blank];rfl)
  have air : Live.post s .guarded c k f ≠ none := by
    intro off
    have drift := carryingRead v rear fore
    rw [arm] at drift after
    simp only [Live.sent,Live.edit,Bool.not_false,↓reduceIte,off,Option.getD_none] at after
    have found := drift.symm.trans after
    simp only [coast,blank] at found
    split at found
    · have := (v.scope found).passed;omega
    contradiction
  rw [arm] at current
  rw [Live.post,current] at air
  dsimp only at air
  split at air
  · contradiction
  split at air
  next fire =>
    rw [Bool.or_eq_true] at fire
    rcases fire with head|hit
    · left
      rw [Bool.and_eq_true] at head
      obtain ⟨loc,free⟩ := head
      have endAt := (Mail.leading s k _).mp (place.symm.trans (eq_of_beq loc))
      have tall : i+1=q := by unfold Line.q;omega
      have back := v.inbound
      have ahead := v.ahead
      rw [arm] at back ahead
      simp only [Live.turnFree,show (Reading.guarded == Reading.literal) = false by rfl,
        Bool.false_or,back,ahead,Bool.and_eq_true] at free
      refine ⟨tall,?_,?_⟩
      · cases rearAt : x (i-1) with
        | none => rfl
        | some b => rw [rearAt] at free; exact Bool.false_ne_true free.1 |>.elim
      cases n : x (i+1) with
      | none => exact .inl rfl
      | some z =>
        rw [n] at free
        have endTag : nextReceipt s .guarded c k false f = true := free.2
        simp only [nextReceipt,Bool.and_eq_true] at endTag
        have eq := endTag.2
        rw [ahead,n] at eq
        change decide ((c.side k).here.addr = ((markAt z).target:ℤ)) = true at eq
        have cols := of_decide_eq_true eq
        rw [v.nextAddr (by rw [n];simp),truth v.toRange n,Mail.unique,spot] at cols
        have lower := v.lower n
        have upper := (v.scope n).stop
        exact .inr ⟨z,rfl,by split at cols <;> omega⟩
    right
    have ahead := v.ahead
    rw [arm] at ahead
    rw [ahead] at hit
    cases n : x (i+1) with
    | none => rw [n] at hit;contradiction
    | some b =>
      rw [n] at hit
      have edge : ((markAt b).target:ℤ) = c.center.here.addr+dir k := eq_of_beq hit
      rw [truth v.toRange n,place,←Mail.sweep,Mail.unique] at edge
      exact ⟨b,rfl,by omega⟩
  contradiction

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
