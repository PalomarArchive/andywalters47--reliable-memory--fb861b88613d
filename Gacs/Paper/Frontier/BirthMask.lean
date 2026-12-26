module

public import Gacs.Paper.Frontier.BirthSealGoal

/-! §20.3. A single real issuing side survives the §10 mask.
Its Create request is active and only its color can be printed. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Newborn
open Eleven Twelve Thirteen Fourteen Gacs.Paper.Uniform
open Template Live Live.Access Live.Desk
open scoped Classical Control
noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {x : Sample} {j b : Bool} (h : Single x j b)
include h

theorem printed (run : Control.Natal.HeadGoal) : Template.next x = Control.Natal.print x.s b := by
  obtain ⟨_,v,r,l,k,c⟩ := h
  have old : x.seen.center = Control.vac x.s :=
    congrArg Upper.peel v
  have live : x.seen.side j = x.old.side j := ite_eq_left l
  have free : x.seen.side (!j) = Control.vac x.s := by
    have g : x.old.side (!j) = Control.vac x.s := congrArg Upper.peel (r.trans v)
    unfold Sample.seen Control.masked
    dsimp only
    rw [g]
    split <;> rfl
  have active : ((x.seen.side j).2.req (!j)).on = true := by rw [live];exact k
  have known : ((Control.cells x.seen).side j).color = b := by
    change (x.seen.side j).2.core.val.color = _
    rw [live];exact c
  have call : Fourteen.birth (Control.requests x.seen) :=
    ⟨show x.seen.center.2.kind = .vac by rw [old];rfl, .inr ⟨j,active⟩⟩
  have color : Control.birthColor x.seen = b := by
    unfold Control.birthColor
    cases j <;> simp only [Bool.not_true,Bool.not_false] at active
    · rw [ite_eq_left active];exact known
    change x.seen.side false = _ at free
    rw [free,ite_eq_right (show ¬ ((Control.vac x.s).2.req true).on = true from Bool.false_ne_true),ite_eq_left active];exact known
  exact (run _ old call).trans (congrArg _ color)

theorem silent :
    Eval.commit Uniform.device Tips x.blur = (Control.blankData x.s).result := by
  have z : x.blur.data.center = Upper.vacancy x.s (Upper.aux x.bottom x.slots) := h.2.1
  have go : ¬Eval.lastAge x.blur := by
    have e : Eval.age x.blur = 0 := by rw [Eval.age,z];rfl
    have a : 0 < x.blur.s.compute := (stages _).2.1
    have f : x.blur.s.compute < x.blur.s.process := (stages _).2.2.1
    unfold Eval.lastAge
    omega
  rw [Eval.commit,ite_eq_right go,z]
  rfl

theorem written (run : Control.Natal.HeadGoal) (p : Plan) : (p.call x.blur).control = Control.Natal.print x.s b := by
  rw [Plan.applied,next_blur,printed h run,silent h]
  rfl

end
end Gacs.Paper.Frontier.Newborn
