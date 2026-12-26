module

public import Gacs.Paper.Frontier.ReceiptTransitRelief
public import Gacs.Paper.Frontier.ReceiptTransitService

/-! §18.1. At an empty sender, the actual Post-mail test for either direction is precisely a clear leading position or the next sender carrying its own stamp. Otherwise the empty slot can only be filled from behind. -/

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

variable {k : Bool} {f : Live.Field} {z : ℤ} {c : Ten.Input Card} {x : Lane}
variable (entry : Motion s k false c f z i x)
include entry

private theorem edgeFree (front : i+1 = (s.Q:ℤ)) :
    Live.turnFree s .guarded c k f = true ↔
      x (i-1) = none ∧ (x (i+1) = none ∨ ∃ p, x (i+1) = some p ∧ p.home = 0) := by
  change (false || ((Live.incoming s c k false f).letter.isNone &&
    ((Live.forward s c k false f).isNone || nextReceipt s .guarded c k false f))) = true ↔ _
  rw [Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,entry.inbound,entry.out]
  apply and_congr
  · cases x (i-1) <;> simp [showAt]
  cases h : x (i+1) with
  | none => simp [showAt]
  | some p =>
    simp only [showAt,Option.map_some,Option.isNone_some,Bool.false_eq_true,false_or,
      Option.some_ne_none,Option.some.injEq,exists_eq_left']
    exact ⟨landingOnly entry rfl front h,fun pos => completedAhead entry h (by omega)⟩

theorem triggered :
    ((c.center.here.addr == Live.endAddr s k && Live.turnFree s .guarded c k f) ||
      (Live.forward s c k false f).any (fun a => (a.target:ℤ) == c.center.here.addr+Live.dir k))
      = true ↔ lamp s.Q i x := by
  have pos : i = z := entry.slot
  rw [entry.out,entry.position, Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Live.Mail.leading]
  unfold lamp
  apply or_congr
  · rw [←pos,show i = (s.Q:ℤ)-1 ↔ i+1 = (s.Q:ℤ) by omega]
    exact and_congr_right (fun h => edgeFree entry (by omega))
  cases eq : x (i+1) with
  | none => simp [showAt]
  | some b =>
    change (((Drain.packet s k _ b).target:ℤ) == Live.Mail.place s k z + Live.dir k) = true ↔ _
    rw [beq_iff_eq,←Live.Mail.sweep,Drain.packet,Live.Mail.target _ _ _ (legalHome entry.scope eq),
      Live.Mail.unique]
    simp [pos]

def imprint (c : Ten.Input Card) (f : Live.Field) (i : ℤ) : Token :=
  ⟨i,c.center.here.age,(Live.issued c.center.here f).flag⟩

theorem unoccupied (member : c.center.here.member = true) (early : c.center.here.age < s.growing)
    (clear : x i = none) :
    Live.sent s .guarded c k false f =
      showAt s k false (if lamp s.Q i x then some (imprint c f i) else coast s.Q x i) := by
  have n : c.center.mail k false f = none := entry.center.trans (by rw [clear];rfl)
  have motion := motion_eq entry
    (fun _ _ _ h => by rw [sub_add_cancel,clear] at h;contradiction)
    (fun _ _ h => by rw [clear] at h;contradiction)
  have off : ¬s.growing ≤ c.center.here.age := not_le.mpr early
  change ((Live.post s .guarded c k f).getD (Live.move s .guarded c k false f)).replace
    (c.center.mail k false f) = _
  rw [Live.post,n,member,decide_eq_false off]
  dsimp only
  simp only [triggered entry,show (Reading.guarded == Reading.literal) = false from rfl,
    Bool.not_true,Bool.false_and,Bool.false_or,Bool.false_eq_true,↓reduceIte]
  split
  · change some (Live.issued c.center.here f) = some (Drain.packet s k false (imprint c f i))
    have pos : i = z := entry.slot
    unfold Drain.packet imprint Live.Mail.mark Live.issued
    dsimp only;rw [entry.position,pos]
  rw [←n];exact motion

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime




