module

public import Gacs.Paper.Uniform.LiveProgram
public import Gacs.Paper.Uniform.LiveLane23

/-! The new receiver acts only for a guarded member before its compute stage.
Every later call keeps the old narrow equation in full. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Access
open Twelve Template
open scoped Classical
noncomputable section

variable {p : Plan} {x : Sample}

theorem cold_late (h : x.s.compute ≤ (current x).head.age) : Fit23.hot p x = false := by
  have e : decide (Fit23.T x < x.s.compute) = false := decide_eq_false (not_lt.mpr h)
  rw [Fit23.hot,e,Bool.and_false]

theorem cold_cut (h : cut x = true) : Fit23.hot p x = false := by
  simp [Fit23.hot,h]

theorem wovenAll (h : Fit23.hot p x = false) :
    (p.call x).effect.mail.narrow =
      Live.weave (looks (input x)) (visible
        (Protection.route (Frontier.Binary.width x.s.next + utility x.s.next) p.codec
          (visit p x) (current x).head (current x).old.votes.order
          (merge (mirror (endingOps p x)) (narrowOps p x))) (sees x)) :=
  funext fun i => wovenBits p x i (.inl h)

theorem cold_done (h : x.s.process ≤ (current x).head.age) : Fit23.hot p x = false :=
  cold_late ((by have := Gacs.Paper.Twelve.stages x.s; omega : x.s.compute ≤ x.s.process).trans h)

theorem cold_begun (h : Protection.begin (visit p x) ≤ (current x).head.age) : Fit23.hot p x = false :=
  cold_done ((Nat.le_add_right _ _).trans h)

/-- The first command of every guarded call from the compute stage on. -/
theorem initial_late (h : x.s.compute ≤ (current x).head.age) :
    initialOps .guarded x = Deck23.lanesOf x.s (pre x) {} :=
  Deck23.stage_late _ _ h

end
end Gacs.Paper.Uniform.Live.Access
