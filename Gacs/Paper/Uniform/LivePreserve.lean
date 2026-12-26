module

public import Gacs.Paper.Uniform.LiveDelivery

/-! I → §19.5. Take the last capture if the read at the
capture age repeats. All subsequent occupied writes to the
same position retain that one bit through the reset read. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk
open Nine Template Access
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} (v : Literal p m) (z : Sample) (k : ℕ)

inductive Keeps (x : Sample) : Sample → Prop
  | first (g : Boot.Ports x) : Keeps x (Boot.observe (machine v) x g)
  | next {y : Sample} (h : Keeps x y) (e : Seen v z y)
      (a : Boot.ordinal y = (layout (machine v) z).base + k)
      (b : (layout (machine v) z).middle k < elapsed y)
      (g : Boot.Ports y) : Keeps x (Boot.observe (machine v) y g)

def Arrived (x : Sample) := ∃ d : Delivery v z k, Keeps v z k (d.sample 0) x

variable {v z k} {x y : Sample}

theorem Keeps.bit (a : Keeps v z k x y) (j : Job v z) :
    (pins y.blur).held = (written (machine v) x).2 := by
  induction a with
  | first => exact fromCenter _ _ _
  | next _ e b u g h =>
    rw [fromCenter,e.step j,b,Geometry.later _ u]
    exact h

theorem Arrived.bit (a : Arrived v z k x) (j : Job v z) :
    (pins x.blur).held = bitAt (inputsOf z.triple) k := by
  obtain ⟨d,h⟩ := a
  exact (h.bit j).trans (d.arrived j)

end
end Gacs.Paper.Uniform.Live.Desk

