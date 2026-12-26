module

public import Gacs.Paper.Uniform.LiveLocalTransfer

/-! §18.5. Each leg starts with an effective reset, even if
the preceding leg had the opposite orientation. At every
moving call the extracted synchronous recurrence feeds the
real serialized stamp when the new stamp fits. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
open Twelve Seventeen Frontier Template Access Twenty
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t n : ℕ}


variable {root : Turn.seat s.next x = 0} {y : Wave.Triple s}
    (h : Colonies v d) (reads : TwoReads v d root y) (a : inside s.next i)
    {l : Leg} (r : Day v y n l)

include h reads a r

theorem reset (first : l.tick = 0) :
    stream v d x (n+1) l.route i = none := by
  apply stampEnd h reads a r
  · simp only [Leg.step,first,beq_self_eq_true,↓reduceIte]
    split <;> rfl
  intro _ e;contradiction

theorem stationary (fixed : l.route.src.start = l.route.dst.start) :
    stream v d x (n+1) l.route i = none := by
  apply stampEnd h reads a r
  · unfold Leg.step
    dsimp only
    rw [fixed]
    simp only [beq_self_eq_true,↓reduceIte]
    split_ifs <;> rfl
  intro _ e;contradiction

theorem stamp (progress : l.tick ≠ 0) (run : l.route.src.start ≠ l.route.dst.start)
    (w : Letter)
    (e : let f := stream v d x n l.route
         (decideMove l.route i f).replace (f i) = w)
    (ok : (Store.header s.next).optional.ok w) :
    stream v d x (n+1) l.route i = w := by
  apply stampEnd h reads a r _ ok
  rw [transition h reads a r progress run]
  exact e

theorem sealed (progress : l.tick ≠ 0) (run : l.route.src.start ≠ l.route.dst.start)
    (edge : (i = 0 ∧ l.route.travel = true) ∨ (i = (s.next.Q:ℤ)-1 ∧ l.route.travel = false))
    (z : Stamp) (w : ℕ) :
    decideMove l.route i (stream v d x n l.route) ≠ .move z w := by
  intro g
  have e := (moveStamp h reads a r progress run g).1
  unfold inside at e
  rcases edge with ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩ <;> rw [e₁,e₂] at e
  · change 0 ≤ (0:ℤ)+(-1) ∧ _ at e;omega
  · change _ ∧ (s.next.Q:ℤ)-1+1 < s.next.Q at e;omega

end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy

