module

public import Gacs.Paper.Uniform.LiveVoteDates

/-! §19.6. One more actual coupled write on a member
trajectory, including a site whose nearer neighbor may
already have entered Process. The votes are exactly the
physical low-register fields, without a separate writer. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Nine Twelve Template Access
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {z : Sample}
  (w : Trace v z) (T : ℕ)

structure Continues : Prop where
  time : reachable z.bottom T
  age : ∀ t, t < T → ∀ i, inside z.bottom i → 65*z.bottom.Q ≤ t → Eval.age (w.row t i).blur = count z.bottom i t
  address : ∀ t, t < T → ∀ i, inside z.bottom i → Eval.address (w.row t i).blur = i
  proper : ∀ t, t < T → ∀ i, inside z.bottom i →
    Eval.Proper Uniform.device (Eval.Buffer Tips) (w.row t i)
  output : ∀ t, t < T → ∀ i, inside z.bottom i → read (w.row (t+1) i) =
    field (machine v) (w.row t i)
  links : ∀ t, t < T → ∀ i, inside z.bottom i → coupling (w.row t i) (w.row t) i

def bank (t : ℕ) (i : ℤ) := Eval.panel Uniform.device Tips .center (w.row t i).blur
def terminal (t : ℕ) (i : ℤ) := Eval.bitAt Uniform.device Tips (w.row t i).blur
def openAt (r : Fin 3) (t : ℕ) (i : ℤ) := Eval.collect (w.row t i).blur r

namespace Continues
variable {w T} (c : Continues w T)
  {t : ℕ} {i : ℤ} (h : t < T) (a : inside z.bottom i)

include c h a
theorem panel : bank w (t+1) i = Eval.keep Uniform.device Tips (w.row t i).blur := by
  have g := congrArg (fun b => (Table.low Access.Local b).2.1) (c.output t h i a)
  exact g.trans (Eval.panel_step Uniform.device (extra m) (feeder (m := m))
    (spare v) (w.row t i) (c.proper t h i a))

theorem fixed (u : ¬Eval.running (w.row t i).blur) (e : ¬Eval.reset (w.row t i).blur) :
    terminal w (t+1) i = terminal w t i := by
  have g := congrArg tape (c.output t h i a)
  have k := g.trans (Eval.rest_step Uniform.device (feeder (m := m))
    (extraStore m) (spare v) (w.row t i) (c.proper t h i a) e u)
  change decide (tape (read (w.row (t+1) i)) 1 = binaryLetter true) = _
  rw [k]; rfl

theorem idle (r : Fin 3) (l : Eval.Lane) (e : ¬openAt w r t i) :
    bank w (t+1) i (r,l) = bank w t i (r,l) := by
  unfold openAt at e
  rw [c.panel h a,Eval.keep,ite_eq_right e]
  rfl

theorem outward (r : Fin 3) (l : Eval.Lane) (e : openAt w r t i) :
    bank w (t+1) i (r,l) =
      if i = (Eval.target z.bottom l:ℤ) then terminal w t i
      else bank w t (Eval.inward (Eval.target z.bottom l) i) (r,l) := by
  have y : (w.row t i).blur.s = z.bottom := w.level t i a
  unfold openAt at e
  rw [c.panel h a,Eval.keep,ite_eq_left e,Eval.relay,c.address t h i a,y]
  obtain ⟨u,v⟩ := c.links t h i a
  unfold Eval.inward
  split
  · rfl
  split
  · exact congrArg (fun n => (Table.low Access.Local n).2.1 (r,l)) v
  exact congrArg (fun n => (Table.low Access.Local n).2.1 (r,l)) u

end Continues
end
end Gacs.Paper.Uniform.Live.Desk.Wave

