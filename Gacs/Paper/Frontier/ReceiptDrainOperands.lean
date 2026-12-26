module

public import Gacs.Paper.Frontier.ReceiptDrainBare

/-! §18.1. Operand-level projection for the asynchronous sweep after the sender closes. The two adjacent-token order checks are local. No synchronous move or full-lane Coherent invariant is included. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Live.Mail Live.Mail.Drain
namespace ClearLine
variable {s : Level} {S D : Type} {A : Scene s S D} {lo hi u v t : Time}
  {axis : ℤ → ℤ} {takeAt : ℤ → S → Option Token}
  {p : Token} {q i : ℤ}

variable {k l : Bool} {f : Live.Field} {z : ℤ} {c : Ten.Input Card} {x : Lane}

def scopedRow (q : ℤ) (x : Lane) :=
  ∀ ⦃i p⦄, x i = some p → Scope q i p

def joinedRow (q : ℤ) (x : Lane) (i : ℤ) :=
  ∀ a b, x i = some a → x (i+1) = some b → Live.Mail.Drain.Pair a b ∨ i+1 = q+b.home

structure Motion (s : Level) (k l : Bool) (c : Ten.Input Card) (f : Live.Field)
    (z i : ℤ) (x : Lane) : Prop where
  scope : scopedRow s.Q x
  pitch : Live.Mail.within s z
  slot : i = offset s l z
  position : c.center.here.addr = Live.Mail.place s k z
  center : c.center.mail k l f = showAt s k l (x i)
  inbound : (Live.incoming s c k l f).letter = showAt s k l (x (i-1))
  out : Live.forward s c k l f = showAt s k (outLane s i) (x (i+1))
  seam : x (i+1) ≠ none → ∀ p, stamped (facing s c k) (packet s k l p) = packet s k (outLane s i) p

structure Operands (s : Level) (k l : Bool) (c : Ten.Input Card) (f : Live.Field)
    (z i : ℤ) (x : Lane) : Prop extends Motion s k l c f z i x where
  later : l = false → s.growing ≤ c.center.here.age

theorem legalHome {r : ℤ} (h : scopedRow s.Q x) (m : x r = some p) :
    Live.Mail.within s p.home := ⟨(h m).start,(h m).stop⟩

variable (viewed : Motion s k l c f z i x)
include viewed

theorem previousTag {r : ℤ} (m : x r = some p) (b : Bool) :
    Live.before .guarded c.center.here k l (some (packet s k l p)) b =
      decide (i ≤ (s.Q:ℤ)+p.home) := by
  have y := legalHome viewed.scope m
  have ⟨a,g⟩ := viewed.pitch
  rw [viewed.slot,Drain.offset]
  cases l
  · rw [ite_eq_right (by decide : ¬ false = true),decide_eq_true (by have := y.1;omega)]
    simp [Live.before,show (Reading.guarded == Reading.literal) = false by rfl]
  rw [ite_eq_left rfl]
  simp only [add_le_add_iff_left]
  exact Live.Mail.goes _ (fun _ => (p.time,p.bit)) viewed.position y b

theorem advanceOK :
    Live.before .guarded c.center.here k l (Live.incoming s c k l f).letter k =
      decide (ready s.Q i x) := by
  rw [viewed.inbound]
  cases m : x (i-1) with
  | none =>
    have r : ready s.Q i x := fun _ y => by rw [m] at y;contradiction
    rw [decide_eq_true r];rfl
  | some a =>
    simp only [showAt,Option.map_some]
    rw [previousTag viewed m]
    simp [Drain.ready,m]

theorem destinationAt (m : x i = some p) :
    ((Reading.guarded == .literal || l) && decide (c.center.here.addr = (packet s k l p).target)) =
      decide (i = (s.Q:ℤ)+p.home) := by
  have y := legalHome viewed.scope m
  have ⟨h,t⟩ := viewed.pitch
  rw [viewed.position,Drain.packet,Live.Mail.target _ _ _ y,viewed.slot,Drain.offset]
  cases l
  · have := y.1
    rw [ite_eq_right (by decide : ¬ false = true),decide_eq_false (show z ≠ (s.Q:ℤ)+p.home by omega)]
    rfl
  simp [Live.Mail.unique]

theorem nextTag (m : x i = some p) :
    Live.ack s c k l f (packet s k l p) = decide (x (i+1) = some p) := by
  rw [Live.ack,←facing,viewed.out]
  cases n : x (i+1) with
  | none => simp [showAt]
  | some b =>
    simp only [showAt,Option.map_some,Option.some.injEq]
    rw [viewed.seam (by rw [n];simp) p]
    exact packet_eq (legalHome viewed.scope m) (legalHome viewed.scope n)
end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
