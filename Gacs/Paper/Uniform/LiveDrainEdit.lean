module

public import Gacs.Paper.Uniform.LiveDrainOrder

/-! §18.1. Every physical motion realizes the lane recurrence, including an empty receiver right at its delivery address. The old-source acknowledgment at the final sending site has the same effect with or without an active Post-mail clause. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Mail.Drain
open Twelve
open scoped Classical
noncomputable section


def carrying (s : Level) (k l : Bool) (u : Ten.Input Card) (f : Field) :=
  (move s .guarded u k l f).replace (u.center.mail k l f)

variable {s : Level} {k l : Bool} {u : Ten.Input Card} {f : Field}
    {j i : ℤ} {e : ℤ → Prop} {x : Lane} {w : ℤ → ℕ × Bool} {a b : Token}

namespace ViewAt
variable (v : ViewAt s k l u f j i e x w)
include v


theorem openSlot (m : x i = none) :
    carrying s k l u f =
    showAt s k l (if ready s.Q i x then x (i-1) else none) := by
  have a : u.center.mail k l f = none := v.center.trans (by rw [m]; rfl)
  have blank (j : Bool) : before .guarded u.center.here k l none j = true := rfl
  simp only [carrying,move,a,v.arriving,ordered,blank,Bool.true_or,Bool.and_true,
    Bool.not_true,Bool.false_eq_true,↓reduceIte]
  by_cases y : ready s.Q i x
  · rw [decide_eq_true y,ite_eq_left rfl,ite_eq_left y,← v.inbound]
    cases (incoming s u k l f).letter <;> rfl
  rw [decide_eq_false y,ite_eq_right y]; rfl

theorem occupied (m : x i = some a) :
    carrying s k l u f =
    showAt s k l (if ready s.Q i x ∧ (x (i+1) = some a ∨ i = (s.Q:ℤ)+a.home)
      then x (i-1) else some a) := by
  have a' : u.center.mail k l f = some (packet s k l a) := v.center.trans (by rw [m]; rfl)
  obtain ⟨ord,back⟩ := v.regular m
  simp only [carrying,move,a',v.arriving,ord,back,Bool.true_or,v.timely m,v.acknowledged m,v.destination m,
    Bool.and_true,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_iff]
  split
  · rw [← v.inbound]
    cases (incoming s u k l f).letter <;> rfl
  rfl

private theorem boundedHold (m : x i = some a) (sender : l = false) :
    reserve s.Q i x e w a ↔
      u.center.here.age < s.growing ∧ reserveHead s .guarded u k f (packet s k false a) = true := by
  subst l
  have idx : i=j := v.slot
  have clock : (w i).1 = u.center.here.age := by rw [v.posted rfl]; rfl
  have marked : (packet s k false a).posted = a.time := rfl
  have label : ((packet s k false a).target:ℤ) = place s k a.home :=
    target _ _ _ (v.valid.label m)
  have empty : (incoming s u k false f).letter.isNone = true ↔ x (i-1) = none := by
    rw [v.inbound]
    cases x (i-1) <;> simp [showAt]
  have front : j = (s.Q:ℤ)-1 ↔ i+1 = (s.Q:ℤ) := by omega
  unfold reserve reserveHead
  simp only [v.timer rfl, v.acknowledged m, clock, Int.toNat_natCast, marked,
    Bool.and_eq_true, decide_eq_true_iff, bne_iff_ne, beq_iff_eq, v.position, leading,
    front, label, ne_eq, trailing, empty]
  tauto

theorem sameWhenBusy (m : x i = some a) (off : ¬ reserve s.Q i x e w a) : sent s .guarded u k l f = carrying s k l u f := by
  cases l
  case true => rfl
  have a' : u.center.mail k false f = some (packet s k false a) := v.center.trans (by rw [m];rfl)
  change ((Live.post s .guarded u k f).getD (move s .guarded u k false f)).replace
    (u.center.mail k false f) = _
  rw [Live.post,a']
  dsimp only
  split
  · rw [← a'];rfl
  split
  next cleared =>
    simp only [Bool.and_eq_true] at cleared
    have start : j=0 := (trailing s k j).mp (v.position.symm.trans (eq_of_beq cleared.1.2))
    have d : i = 0 := v.slot.trans start
    have f' : x (i-1) = none := v.valid.outside (.inl (by omega))
    have r : ready s.Q i x := fun _ y => by rw [f'] at y;contradiction
    have ack' := cleared.2
    rw [v.acknowledged m,decide_eq_true_iff] at ack'
    rw [v.occupied m,ite_eq_left ⟨r,Or.inl ack'⟩,f']
    rfl
  split
  next hold =>
    exfalso
    apply off
    apply (v.boundedHold m rfl).mpr
    refine ⟨?_,hold⟩
    rename_i denied _
    simp [v.member] at denied
    exact denied.1
  rw [← a'];rfl

theorem whenBusy (m : x i = some a) :
    sent s .guarded u k l f = showAt s k l (next s.Q x e w i) := by
  by_cases on : reserve s.Q i x e w a
  · have sender : l = false := by
      have y := v.isLand
      have b := on.1
      cases l <;> simp_all
      omega
    subst l
    have ⟨time,hold⟩ := (v.boundedHold m rfl).mp on
    have no : u.center.here.addr ≠ endAddr s (!k) := by
      rw [v.position,ne_eq,trailing]
      have := (v.valid.span m).passed
      have := (v.valid.span m).start
      have := on.2.2.1
      have d : i=j := v.slot
      omega
    have typ : u.center.mail k false f = some (packet s k false a) := v.center.trans (by rw [m];rfl)
    simp [sent,edit,post,v.member,not_le.mpr time,typ,no,hold,next,v.span,m,on]
    rfl
  rw [v.sameWhenBusy m on,v.occupied m,next,ite_eq_left v.span,m]
  simp only [on,↓reduceIte]
end ViewAt


end
end Gacs.Paper.Uniform.Live.Mail.Drain



