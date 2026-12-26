module

public import Gacs.Paper.Frontier.CallerTwice
public import Gacs.Paper.Frontier.CallerMustOld

/-! The part of CallerTwice that was proved through the order and vote-bank laws of the former writer. Statements and names are unchanged. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Live.Parity
open Live.Caller (outcome)
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
open Stage.Ballot (ageAt sourceAt)
open Fifteen
variable {x : ℤ} {u b t w z : Time}
open Stage Stage.Pending
variable (e : j.Pending) (d : e.Successive w z t)
    (f : Gap15.funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (dry : j.clearBand e.y (leadIn j.s w) t) (stop : t ≤ e.v)
include d f room dry stop

theorem twice :
    ∃ b ≤ z, e.atDecision w b ∧
      ((∃ i < j.s.Q, (stateRow j.r j.h e.y b i).doomed = true) ∨
        Field.wipe a j e.y (seedAt j.s w) b ∨ ∀ (q : Ten.Input (Control.S j.s.next)), q.center.2 = (e.readAt w).2.1 →
          ∀ r : Control.Decision, ∃ i : Fin (Binary.width j.s.next),
            Field.repeated a j e.y (seedAt j.s w) b i.val
              (Binary.code (Control.put (Control.step j.s.next q) r) i)) := by
  obtain ⟨b,bz,go,bad⟩ := must a j e d f room dry stop
  refine ⟨b,bz,go,?_⟩
  by_cases dead : ∃ i < j.s.Q, (stateRow j.r j.h e.y b i).doomed = true
  · exact .inl dead
  right
  rcases bad.resolve_left dead with yes|wrong
  · exact .inl yes
  right
  have alive : j.undoomed e.y b := fun i k =>
    Bool.eq_false_iff.mpr (fun h => dead ⟨i,k,h⟩)
  have cs := clipped e d f room dry stop bz go alive
  have ray := Field.surveyed a j cs.start (firstTime e d go) cs.high
    (early e d d.initial).opening (room_of_width _ room)
  intro q prior r
  obtain ⟨i,h⟩ := wrong q prior r
  exact ⟨i,Field.two a j ray (early e d d.initial).opening (room_of_width _ room) i _ h⟩

end
end Gacs.Paper.Frontier.Caller

