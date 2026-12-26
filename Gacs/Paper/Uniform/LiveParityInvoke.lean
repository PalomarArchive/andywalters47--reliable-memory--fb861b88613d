module

public import Gacs.Paper.Uniform.LiveParityIssue

/-! §19.1. A product instruction loads its two sources into
80 and 81, performs the field product and then copies its output
to a protected destination. The argument bits come from either
a specified old box or a computed constant, never from a new field. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}


structure Inputs where
  a : ℕ → Act
  b : ℕ → Act
  dest : ℕ

def cost (w : ℕ) := productCost w + 3

def invoke (w : ℕ) (g : Inputs) : Job := fun z i =>
  if z = 0 then write left (g.a i)
  else if z = 1 then write right (g.b i)
  else if z < productCost w + 2 then product w (z-2) i
  else write g.dest (.copy (none,acc))

variable {x : Trace} {g : Inputs}

theorem inside (p : Plays w x t (cost w) (invoke w g)) :
    Plays w x (t+2) (productCost w) (product w) := by
  apply p.block (by unfold cost;omega)
  intro z l
  funext i
  rw [invoke,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
    Nat.add_sub_cancel_left]

def observe (a : ℕ → Act) (d : ℕ) (x : Trace) (t : ℕ) (y : Wire.Row d) :=
  ∀ i : Fin (RS.width d), ∀ old,
    actBit (source (x t) i) old (a i) = y i

def constant (a : ℕ → Bool) (i : ℕ) := Act.fill (a i)
def fromSlot (k : ℕ) (_ : ℕ) := Act.copy (none,k)

theorem observed_constant {a : ℕ → Bool} {r : Wire.Row d}
    (e : ∀ i : Fin (RS.width d), a i = r i) :
    observe (constant a) d x t r := fun i _ => e i

theorem observed_slot (d k t : ℕ) (x : Trace) :
    observe (fromSlot k) d x t (sheet d x t k) := fun _ _ => rfl

theorem after_load (p : Plays w x t (cost w) (invoke w g))
    (a : left < k) (b : k < Slot.boxes) (e : i < w) :
    x (t+1) i k = x t i k := by
  have q := p 0 (by unfold cost;omega) i e k b
  rw [invoke,ite_eq_left rfl,other _ a.ne',actBit] at q
  exact q

theorem available_slot (p : Plays (RS.width d) x t (cost (RS.width d)) (invoke (RS.width d) g))
    (a : left < k) (b : k < Slot.boxes) :
    observe (fromSlot k) d x (t+1) (sheet d x t k) :=
  fun i _ => after_load p a b i.isLt

theorem changed (p : Plays (RS.width d) x t (cost (RS.width d)) (invoke (RS.width d) g))
    (pos : g.dest < Slot.boxes) {a b : Wire.Row d}
    (h : observe g.a d x t a) (e : observe g.b d x (t+1) b) :
    sheet d x (t+cost (RS.width d)) g.dest = Wire.mul a b := by
  have l : sheet d x (t+2) left = a := by
    funext i
    have l := p 0 (by unfold cost;omega) i i.isLt left (by decide)
    have r := p 1 (by unfold cost;omega) i i.isLt left (by decide)
    rw [invoke,ite_eq_left rfl,written] at l
    rw [invoke,ite_eq_right (by decide),ite_eq_left rfl,other _ (by decide : left ≠ right),
      actBit] at r
    exact r.trans (l.trans (h i _))
  have r : sheet d x (t+2) right = b := by
    funext i
    have r := p 1 (by unfold cost;omega) i i.isLt right (by decide)
    rw [invoke,ite_eq_right (by decide),ite_eq_left rfl,written,e i] at r
    exact r
  have value := product_result (d:=d) (inside p)
  rw [l,r] at value
  funext i
  have q := p (productCost (RS.width d)+2) (by unfold cost;omega) i i.isLt g.dest pos
  rw [invoke,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    written,actBit] at q
  change x _ _ _ = x (t+(productCost (RS.width d)+2)) i acc at q
  rw [show t+(productCost (RS.width d)+2)+1 = t+cost (RS.width d) by unfold cost;omega,
    show t+(productCost (RS.width d)+2) = t+2+productCost (RS.width d) by omega] at q
  exact q.trans (congrFun value i)


end
end Gacs.Paper.Uniform.Live.Parity

