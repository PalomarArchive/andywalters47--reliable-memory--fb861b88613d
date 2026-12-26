module

public import Gacs.Paper.Frontier.ReceiptChannelIndex

/-! §18.1. Keep the raw orientation, unrounded address and original age and bit on either travel direction. -/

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

def write (r : Line) (s : Level) (land : Bool) (y : Option Token) := y.map (r.parcel s land)

structure Range (r : Line) (s : Level) (x : Lane) : Prop where
  scope : scopedRow (r.q s) x
  lower : ∀ ⦃i p⦄, x i = some p → (r.L:ℤ) ≤ p.home

structure Window (r : Line) (s : Level) (x : Lane) (i : ℤ)
    (c : Ten.Input Card) (f : Live.Field) : Prop extends Range r s x where
  inside : r.inside s i
  pos : c.center.here.addr = Mail.place s r.k (r.loc s i)
  body : c.center.here.member = true ↔ r.role s i
  center : c.center.mail r.k (r.land s i) f = write r s (r.land s i) (x i)
  inbound : (Live.incoming s c r.k (r.land s i) f).letter = write r s (r.land s i) (x (i-1))
  ahead : Live.forward s c r.k (r.land s i) f = write r s (r.land s (i+1)) (x (i+1))
  face : x (i+1) ≠ none → facing s c r.k =
    if r.land s i = r.land s (i+1) then .same else r.across
  nextAddr : x (i+1) ≠ none → (c.side r.k).here.addr = Mail.place s r.k (r.loc s (i+1))

theorem Range.home (ok : Range r s x) (m : x h = some p) :
    Mail.within s (r.raw p).home := shifted (ok.lower m) (ok.scope m).stop

theorem truth {l : Bool} (ok : Range r s x) (m : x h = some p) :
    ((r.parcel s l p).target:ℤ) = Mail.place s r.k (p.home - r.L) :=
  Mail.target _ _ _ (ok.home m)

theorem stamp_across (r : Line) (s : Level) (p : Token) :
    stamped r.across (r.parcel s false p) = r.parcel s true p := by
  unfold Line.across Line.parcel
  cases h : r.touches <;> rfl

namespace Window
variable (v : Window r s x i c f)
include v
local notation "l" => r.land s i
local notation "q" => r.q s

theorem previousTag (m : x h = some p) (d : Bool) :
    Live.before .guarded c.center.here r.k l (some (r.parcel s l p)) d =
      decide (i ≤ q + p.home) := by
  have low := v.lower m
  have high := (seamRange r s).2
  simp only [Live.before,show (Reading.guarded == Reading.literal) = false by rfl,
    Bool.false_eq_true,↓reduceIte,v.pos,truth v.toRange m,spot]
  cases e : l with
  | true =>
    simp only [Bool.not_true,Bool.false_or,↓reduceIte]
    cases r.k <;> simp [Mail.place,dir] <;> omega
  | false =>
    have stop : i < r.seam s := by simp [Line.land] at e; omega
    exact (decide_eq_true (by omega)).symm

theorem readyAt :
    Live.before .guarded c.center.here r.k l (Live.incoming s c r.k l f).letter r.k =
      decide (Drain.ready q i x) := by
  rw [v.inbound]
  cases m : x (i-1) with
  | none =>
    have a : Drain.ready q i x := fun _ y => by rw [m] at y;contradiction
    rw [decide_eq_true a];rfl
  | some z =>
    simp only [write,Option.map_some]
    rw [v.previousTag m]
    simp [Drain.ready,m]

theorem terminal (m : x i = some p) :
    ((Reading.guarded == .literal || l) && decide (c.center.here.addr = (r.parcel s l p).target)) =
      decide (i = q + p.home) := by
  rw [v.pos,truth v.toRange m,spot]
  cases e : l
  · have stop : i < r.seam s := by simp [Line.land] at e;omega
    have := v.lower m
    have := (seamRange r s).2
    rw [decide_eq_false (show i ≠ q + p.home by omega)]
    rfl
  simp only [Bool.or_true,Bool.true_and,↓reduceIte,Mail.unique]
  apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_iff,decide_eq_true_iff];omega

theorem nextTag (m : x i = some p) :
    Live.ack s c r.k l f (r.parcel s l p) = decide (x (i+1) = some p) := by
  rw [Live.ack,←facing,v.ahead]
  cases n : x (i+1) with
  | none => simp [write]
  | some b =>
    have face : stamped (facing s c r.k) (r.parcel s l p) = r.parcel s (r.land s (i+1)) p := by
      rw [v.face (by rw [n];simp)]
      split
      next same => rw [same];rfl
      next diff =>
        have e₀ : l = false := by unfold Line.land at *; simp at diff ⊢; omega
        have e₁ : r.land s (i+1) = true := by unfold Line.land at *; simp at diff ⊢; omega
        rw [e₀,e₁,stamp_across]
    rw [face]
    simp only [write,Option.map_some,Option.some.injEq]
    rw [Line.parcel,Line.parcel,Drain.packet_eq (v.toRange.home m) (v.toRange.home n)]
    simp only [show r.raw b = r.raw p ↔ b = p from ⟨rawEq,fun d => d ▸ rfl⟩]
end Window

end Channel

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
