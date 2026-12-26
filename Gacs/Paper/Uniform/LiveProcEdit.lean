module

public import Gacs.Paper.Uniform.LiveProcBoxes
public import Gacs.Paper.Uniform.LiveNarrow

/-! §19.11. The three scalar Process operations as actual bit
updates. Mark inserts the draw into a new bank, not in place.
Any extra payload vote has a disjoint destination. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve
open scoped Classical
noncomputable section

namespace Proc


open Twenty
def mark (x : Thread) : Thread := fun k => if k = 108 then x 8 ^^ x 110 else x k
def tallyVote (x : Thread) := Live.majority (x 10) (x 12) (x 14)
def voted (x : Thread) : Thread := fun k => if k = 8 then tallyVote x else x k

private theorem away (b : Ten.Input View) (o : Orders) (u : Bool → Bool)
    (k : ℕ) (h : test k) (q : saved k → action o k = Mail.idle) :
    weave b (visible (merge (mirror o) {}) u) k = b.center.old.narrow k := by
  apply agrees _ _ _ k h
  by_cases a : saved k
  · rcases a with rfl|rfl <;> exact q (by unfold saved;decide)
  simp only [action,mirror,hidden h a,Bool.false_eq_true,ite_false];rfl

theorem markWrites : acts (assign overlay) mark := by
  intro adv s b o u h k g
  change weave b (visible (merge (mirror (overlay o)) {}) u) k = _
  by_cases e : k = 108
  · subst k
    have n : o.move 108 = none := congrArg Prod.fst (h _ (.inr rfl))
    have read : lines b.center 8 = b.center.old.narrow 8 := rfl
    have draw : lines b.center 110 = b.center.old.narrow 110 := rfl
    simp [weave,visible,merge,mirror,overlay,Orders.act,mark,n,Slot.box,markedSlot,Slot.work,drawSlot,
      Slot.hold,show sharedSlot 108 = true by decide,show Ribbon.stored 108 = true by decide,
      actBit,atSide,screen,absent,read,draw]
  rw [mark,ite_eq_right e]
  apply away _ _ _ _ g
  intro w
  have k₀ : k = 8 := w.resolve_right e
  subst k
  exact h _ (.inl rfl)

variable (v : Visit) {n w : ℕ} (c : Command v.s n w)

theorem commitWrites : acts (v.commit c) voted := by
  intro adv s b o u h k g
  let y := o.majority Slot.hold (Slot.vote 0) (Slot.vote 1) (Slot.vote 2)
  let z := if c.fromMail.isSome then y.majority Slot.updated (Slot.check 0) (Slot.check 1)
      (Slot.check 2) else y
  change weave b (visible (merge (mirror z) {}) u) k = _
  by_cases e : k = 8
  · subst k
    have n : o.move 8 = none := congrArg Prod.fst (h _ (.inl rfl))
    have a : lines b.center 10 = b.center.old.narrow 10 := rfl
    have d : lines b.center 12 = b.center.old.narrow 12 := rfl
    have f : lines b.center 14 = b.center.old.narrow 14 := rfl
    unfold z y
    split <;> simp [weave,visible,merge,mirror,Orders.majority,Orders.act,voted,tallyVote,n,
      Slot.box,Slot.hold,Slot.vote,Slot.updated,show sharedSlot 8 = true by decide,
      show Ribbon.stored 8 = true by decide,actBit,atSide,screen,absent,a,d,f]
  rw [voted,ite_eq_right e]
  apply away _ _ _ _ g
  intro h₀
  have k₀ : k = 108 := h₀.resolve_left e
  subst k
  unfold z y
  split <;> exact h _ (.inr rfl)

theorem copied (read : Bool) (a b t : ℕ) (h : Ribbon.stored (2*a) = true) :
    acts (v.comp read a b t) (transfer (2*a) (2*b)) := by
  intro adv s z o u ho k g
  change weave z (visible (merge (mirror o) (({} : Orders).act (2*b) (.copy (none,2*a)))) u) k = _
  by_cases e : k = 2*b
  · have r : lines z.center (2*a) = z.center.old.narrow (2*a) := by
      rw [lines,feed,ite_eq_left h]
    have keep := (small g).2
    subst k
    simp [weave,visible,merge,mirror,Orders.act,transfer,keep,screen,copyShown,absent,actBit,atSide,r]
  rw [transfer,ite_eq_right e,← agrees z o u k g (standby o ho k g)]
  simp only [weave,visible,merge,Orders.act,ite_eq_right e]
  rfl

end Proc

end
end Gacs.Paper.Uniform.Live.Systematic
