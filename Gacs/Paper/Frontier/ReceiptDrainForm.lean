module

public import Gacs.Paper.Frontier.ReceiptTerminalGate

/-! §18.1. The address-free old-data update when Posting is disabled. Local pair consistency at the old read suffices, without any synchronous suffix or settlement premise. -/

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

def coast (q : ℤ) (x : Lane) (i : ℤ) : Option Token :=
  match x i with
  | none => if Drain.ready q i x then x (i-1) else none
  | some p =>
    if Drain.ready q i x ∧ (x (i+1) = some p ∨ i = q+p.home)
    then x (i-1) else some p

variable {k l : Bool} {f : Live.Field} {z : ℤ} {c : Ten.Input Card} {x : Lane}

section
variable (viewed : Operands s k l c f z i x)
include viewed

theorem coasting :
    sent s .guarded c k l f = carrying s k l c f := by
  cases l
  case true => rfl
  have late := viewed.later rfl
  change ((Live.post s .guarded c k f).getD (Live.move s .guarded c k false f)).replace
    (c.center.mail k false f) = _
  rw [Live.post,decide_eq_true late,Bool.or_true,Bool.true_or,ite_eq_left rfl];rfl

end

variable (viewed : Motion s k l c f z i x)
include viewed

theorem compareOld (rear : joinedRow s.Q x (i-1)) (fore : joinedRow s.Q x i)
    (m : x i = some p) :
    (Live.ordered k (some (Drain.packet s k l p)) (Live.forward s c k l f) ||
      nextReceipt s .guarded c k l f) = true ∧
    (Live.ordered (!k) (some (Drain.packet s k l p)) (Live.incoming s c k l f).letter ||
      oldReceipt .guarded c k l f) = true := by
  rw [viewed.out,viewed.inbound]
  constructor
  · cases n : x (i+1) with
    | none => rfl
    | some b =>
      rcases fore _ _ m n with pair|atEnd
      · rw [Bool.or_eq_true]; exact (.inl
          (Live.Mail.compare _ _ _ (fun _ => (p.time,p.bit)) (fun _ => (b.time,b.bit))
          (legalHome viewed.scope m) (legalHome viewed.scope n) pair.range).1)
      rw [Bool.or_eq_true]; exact (.inr (completedAhead viewed n atEnd))
  cases n : x (i-1) with
  | none => rfl
  | some b =>
    rcases rear b p n (by simpa only [sub_add_cancel] using m) with pair|atEnd
    · rw [Bool.or_eq_true]; exact (.inl
        (Live.Mail.compare _ _ _ (fun _ => (b.time,b.bit)) (fun _ => (p.time,p.bit))
        (legalHome viewed.scope n) (legalHome viewed.scope m) pair.range).2)
    rw [Bool.or_eq_true]; exact (.inr (completedHere viewed m (by simpa using atEnd)))

theorem motion_eq (rear : joinedRow s.Q x (i-1)) (fore : joinedRow s.Q x i) :
    Drain.carrying s k l c f = showAt s k l (coast s.Q x i) := by
  rw [coast]
  cases m : x i with
  | none =>
    have clear : c.center.mail k l f = none := viewed.center.trans (by rw [m];rfl)
    have blank (j : Bool) : Live.before .guarded c.center.here k l none j = true := rfl
    simp only [Drain.carrying,Live.move,clear,advanceOK viewed,Live.ordered,blank,Bool.and_true,Bool.true_or,
      Bool.not_true,Bool.false_eq_true,↓reduceIte]
    by_cases y : Drain.ready s.Q i x
    · rw [decide_eq_true y,ite_eq_left rfl,ite_eq_left y,←viewed.inbound]
      cases (Live.incoming s c k l f).letter <;> rfl
    rw [decide_eq_false y,ite_eq_right y];rfl
  | some p =>
    have prev : c.center.mail k l f = some (Drain.packet s k l p) :=
      viewed.center.trans (by rw [m];rfl)
    obtain ⟨ord,back⟩ := compareOld viewed rear fore m
    simp only [Drain.carrying,Live.move,prev,advanceOK viewed,ord,back,Bool.true_or,previousTag viewed m,
      decide_eq_true (viewed.scope m).coming,nextTag viewed m,destinationAt viewed m,
      Bool.and_true,Bool.not_true,Bool.false_eq_true,↓reduceIte]
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_iff]
    split
    · rw [←viewed.inbound]
      cases (Live.incoming s c k l f).letter <;> rfl
    rfl

omit viewed in
theorem coast_eq (op : Operands s k l c f z i x)
    (rear : joinedRow s.Q x (i-1)) (fore : joinedRow s.Q x i) :
    sent s .guarded c k l f = showAt s k l (coast s.Q x i) :=
  (coasting op).trans (motion_eq op.toMotion rear fore)

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

