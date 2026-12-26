module

public import Gacs.Paper.Frontier.ReceiptCoilCommit

/-! §18.1. Map both signed endpoints to their exact From and To fields, with the original bank orientation. -/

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
theorem endpoints (z : Token) (top : z.home=q-1)
    (low : b.home=r.L)
    (arm : ¬r.role s i) {e₁ e₂ : Bool} :
    Live.relayPair s .guarded c.center.here k (some (r.parcel s e₁ z)) (some (r.parcel s e₂ b)) = true ∧
    Live.relayPair s .guarded c.center.here (!k) (some (r.parcel s e₂ b)) (some (r.parcel s e₁ z)) = true := by
  have old := Bool.eq_false_iff.mpr (mt v.body.mp arm)
  have rz : (r.raw z).home=s.Q-1 := by simp only [Line.raw];unfold Line.q at top;omega
  have rb : (r.raw b).home=0 := by simp [Line.raw,low]
  have separated : r.touches = false := by
    have pos : r.L ≠ 0 := by unfold Line.role at arm; omega
    simp [Line.touches,pos]
  simp only [Live.relayPair,old,Line.parcel,separated,Bool.and_false,Drain.packet,Mail.mark,rz,rb,Option.any,
    Bool.not_not]
  cases r.k <;> simp [Live.endAddr,Mail.place,show (Reading.guarded == Reading.guarded) = true by rfl]

theorem pairChecks (rear : Joint r.L q (i-1) x) (fore : Joint r.L q i x)
    (m : x i = some p) :
    ((Live.ordered k (some (markAt p)) (Live.forward s c k l f) ||
      nextReceipt s .guarded c k l f) ||
      Live.relayPair s .guarded c.center.here k (some (markAt p)) (Live.forward s c k l f)) = true ∧
    ((Live.ordered (!k) (some (markAt p)) (Live.incoming s c k l f).letter ||
      oldReceipt .guarded c k l f) ||
      Live.relayPair s .guarded c.center.here (!k) (some (markAt p)) (Live.incoming s c k l f).letter) = true := by
  rw [v.ahead,v.inbound]
  constructor
  · cases n : x (i+1) with
    | none => rfl
    | some a =>
      rw [Bool.or_eq_true,Bool.or_eq_true]
      rcases fore _ _ m n with pair|done|⟨on,live,high,low⟩
      · left;left
        have := pair.range
        exact (Live.Mail.compare k false false (fun _ => (p.time,p.bit)) (fun _ => (a.time,a.bit))
          (v.toRange.home m) (v.toRange.home n) (by dsimp [Line.raw];omega)).1
      · exact .inl (.inr (v.completed n done))
      exact .inr (endpoints v p high low (by unfold Line.role;omega) (e₁:=l) (e₂:=r.land s (i+1))).1
  cases n : x (i-1) with
  | none => rfl
  | some a =>
    rw [Bool.or_eq_true,Bool.or_eq_true]
    rcases rear a p n (by simpa only [sub_add_cancel] using m) with pair|done|⟨on,live,high,low⟩
    · left;left
      have := pair.range
      exact (Live.Mail.compare k false false (fun _ => (a.time,a.bit)) (fun _ => (p.time,p.bit))
        (v.toRange.home n) (v.toRange.home m) (by dsimp [Line.raw];omega)).2
    · exact .inl (.inr (v.completedHere m (by simpa using done)))
    exact .inr (endpoints v a high low (by unfold Line.role;omega) (e₁:=l) (e₂:=l)).2

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
