module

public import Gacs.Paper.Frontier.ReceiptTransitDate
public import Gacs.Paper.Frontier.ReceiptDrainActs

/-! §18.1. Keep the only occupied-head reservation explicit, including its age guard. On empty, a new post irrefutably has this site’s source and target. -/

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

variable (entry : Motion s k l c f z i x)
    (rear : joinedRow s.Q x (i-1)) (fore : joinedRow s.Q x i)
include entry rear fore

omit entry rear fore in
def HeadRule (s : Level) (k l : Bool) (c : Ten.Input Card) (f : Live.Field)
    (i : ℤ) (x : Lane) (p : Token) : Prop :=
  i = (s.Q:ℤ)-1 ∧ x (i-1) = none ∧
  Live.sent s .guarded c k l f = some (Drain.packet s k l p) ∧
  c.center.here.age ≤ p.time+2*s.Q ∧ p.time ≤ c.center.here.age+2*s.Q

theorem busy (m : x i = some p) :
    Live.sent s .guarded c k l f = showAt s k l (coast s.Q x i) ∨
    HeadRule s k l c f i x p := by
  have motion := motion_eq entry rear fore
  cases l
  case true => exact .inl motion
  have addr : c.center.mail k false f = some (Drain.packet s k false p) :=
    entry.center.trans (by rw [m];rfl)
  change ((Live.post s .guarded c k f).getD (Live.move s .guarded c k false f)).replace
    (c.center.mail k false f) = _ ∨ _
  rw [Live.post,addr]
  dsimp only
  split
  · left;rw [←addr];exact motion
  split
  next clear =>
    left
    simp only [Bool.and_eq_true] at clear
    have start : z=0 := (Live.Mail.trailing s k z).mp
      (entry.position.symm.trans (eq_of_beq clear.1.2))
    have pos : i = 0 := entry.slot.trans start
    have outside : x (i-1) = none := by
      by_contra off
      obtain ⟨b,seen⟩ := Option.ne_none_iff_exists'.mp off
      have := (entry.scope seen).range
      omega
    have can : Drain.ready s.Q i x := fun _ h => by rw [outside] at h;contradiction
    have ack := clear.2
    rw [nextTag entry m,decide_eq_true_iff] at ack
    rw [coast,m]
    dsimp only
    rw [ite_eq_left (And.intro can (Or.inl ack)),outside];rfl
  split
  next held =>
    right
    have here : c.center.here.addr = Live.endAddr s k := by
      simp only [Live.reserveHead,Bool.and_eq_true,beq_iff_eq] at held
      exact held.1.1.1.1.1.2
    have position : i = (s.Q:ℤ)-1 := entry.slot.trans
      ((Live.Mail.leading s k z).mp (entry.position.symm.trans here))
    have empty : x (i-1) = none := by
      simp only [Live.reserveHead,Bool.and_eq_true,entry.inbound] at held
      have h := held.1.1.1.2
      cases mark : x (i-1) with
      | none => rfl
      | some a => rw [mark] at h; contradiction
    have paid := held
    simp only [Live.reserveHead,Bool.and_eq_true,decide_eq_true_eq] at held
    refine ⟨position,empty,?_,held.1.2,held.2⟩
    change ((Live.post s .guarded c k f).getD (Live.move s .guarded c k false f)).replace
      (c.center.mail k false f) = _
    rw [Live.post,addr]
    dsimp only
    split_ifs; rfl
  left; rw [←addr];exact motion

theorem realChoice :
    Live.sent s .guarded c k l f = showAt s k l (coast s.Q x i) ∨
    (x i = none ∧ i < s.Q ∧ ∃ p, Live.sent s .guarded c k l f = some (Drain.packet s k l p) ∧
      p.home = i ∧ Live.Mail.within s p.home) ∨
    ∃ p, x i = some p ∧ HeadRule s k l c f i x p := by
  cases m : x i with
  | some a =>
    rcases busy entry rear fore m with act|head
    · exact .inl act
    exact .inr (.inr ⟨a,rfl,head⟩)
  | none =>
    have motion := motion_eq entry rear fore
    cases l
    case true => exact .inl motion
    have n : c.center.mail k false f = none := entry.center.trans (by rw [m];rfl)
    by_cases off : Live.post s .guarded c k f = none
    · left
      change ((Live.post s .guarded c k f).getD (Live.move s .guarded c k false f)).replace
        (c.center.mail k false f) = _
      rw [off];exact motion
    have fired : Live.post s .guarded c k f = some (.post (Live.issued c.center.here f)) := by
      rw [Live.post,n] at off ⊢
      dsimp only at off ⊢
      split_ifs at * <;> first | contradiction | rfl
    have pos : i = z := entry.slot
    refine .inr (.inl ⟨rfl,pos.trans_lt entry.pitch.2,⟨z,c.center.here.age,
      (Live.issued c.center.here f).flag⟩,?_,pos.symm,entry.pitch⟩)
    change ((Live.post s .guarded c k f).getD (Live.move s .guarded c k false f)).replace
      (c.center.mail k false f) = _
    rw [fired]
    change some (Live.issued c.center.here f) = _
    unfold Drain.packet Live.Mail.mark Live.issued
    dsimp only;rw [entry.position]
end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime



