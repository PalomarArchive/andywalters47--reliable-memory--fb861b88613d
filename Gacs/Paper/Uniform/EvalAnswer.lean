module

public import Gacs.Paper.Uniform.EvalRows
public import Gacs.Paper.Uniform.EvalBallot

/-! I → F, 19.5–7. The observed strip produces precisely the
bits of the actual simulated deterministic output. The fixed
machine runs the very same syntax that writes these work fields.
The upper argument is an old raw triple, separate from the
many local lower writes needed to evaluate it. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template.Eval
open Nine Twelve Frontier
open scoped Classical
noncomputable section

variable (w : Writer) (z : Sample)

private theorem image (h : Table.clean z) :
    Binary.code (Table.output w z).1 = (z.slots.bus z.bottom).controlOf
      (Nine.runRules (w.rules calls) z.F z.triple) := by
  let b := z.slots.bus z.bottom
  have t := w.correct calls z.bottom z.slots z.data h
  rw [← b.controlOf_proj (Binary.code (Table.output w z).1) (Table.output w z).2]
  change b.controlOf (Upper.project z.bottom z.slots (Table.output w z)).1 = _
  rw [Table.output,t]
  exact b.control_execute _ _

def price (A : ℕ) := Fabric.bill (w.rules calls) A z.bottom z.slots
def input (A : ℕ) :=
  (w.source calls (Fabric.multiplier A z.bottom.plan.h)).interpr ++
    Nine.formInput (w.rules calls) z.F z.triple

abbrev Display := Gacs.Paper.Rows ℤ (Full Uniform.device.work)

variable {α : Type} [Fintype α] [Nonempty α] (b : Adjunct α) (f : Feeder)
  (s : Table.Spare) (A : ℕ) (η : Display) (v : ℕ)

def self := write Uniform.device b f s

abbrev session := Screen Uniform.device f (localTracks Uniform.device b) s
  (input (self b f s) z A) (price (self b f s) z A).space η
  (price (self b f s) z A).time v

private theorem digit (h : Fabric.affordable A z.bottom z.slots.utility)
    (run : session z b f s A η v) (i : Fin z.q) :
    η v ((1:ℤ)+i.val) 1 =
      binaryLetter (Nine.runRules ((self b f s).rules calls) z.F z.triple i) := by
  let w := self b f s
  have c := w.computes calls (Fabric.multiplier A z.bottom.plan.h) z.bottom z.slots
    (Fabric.narrow _ _ _ A h)
  exact run.run.reads (c.2 z.triple) run.windows i

theorem source (h : Fabric.affordable A z.bottom z.slots.utility)
    (e : (price (self b f s) z A).space + 1 ≤ z.bottom.Q) (g : Table.clean z)
    (run : session z b f s A η v) (l : Lane) :
    η v (target z.bottom l) 1 = binaryLetter (expected (Table.output (self b f s) z).1 l) := by
  let w := self b f s
  let d := (Table.output w z).1
  have a := from_space z.bottom z.slots (w.rules calls) A e
  rw [exact_place (by omega)]
  obtain ⟨k,t⟩ := labelled d l
  rw [image w z g] at t
  let i : Fin (Binary.width z.s) := ⟨place z.s l,k⟩
  let bus := z.slots.bus z.bottom
  let j := Fin.castAdd bus.tail (Fin.castAdd bus.utility i)
  have m := digit z b f s A η v h run j
  rw [Nat.cast_add,Nat.cast_one]
  exact m.trans (congrArg binaryLetter t)

end
end Gacs.Paper.Uniform.Template.Eval
