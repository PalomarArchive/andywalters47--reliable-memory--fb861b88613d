module

public import Gacs.Paper.Uniform.LiveSwitch

/-! I → F. A wide-only copy cannot overwrite the narrow
continuation before re-encoding. Applies also while either
half of a payload codec is running, for all masks and gates. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live

variable (i : Ten.Input View) (o : Orders) (r : Rows)
  (seen : Bool → Bool) (job : Option Need)

def bulkOnly : Option Need → Prop
  | none => True
  | some n => ∃ j, n.scope = .payload j

private theorem projection (h : bulkOnly job) :
    narrowRow o r job = merge (mirror o) {} := by
  cases job with
  | none => rfl
  | some n =>
    obtain ⟨j,e⟩ := h
    simp only [narrowRow,Option.map,scalarJob,e,Option.getD]

theorem isolated (a : ℕ) (k : Ribbon.stored a = true)
    (e : sharedSlot a = false) (h : bulkOnly job) :
    weave i (visible (narrowRow o r job) seen) a = i.center.old.narrow a := by
  rw [projection o r job h]
  simp [weave,k,visible,merge,mirror,e,screen,actBit]

/-- Protected in both bands, including the gate stage and
the two transfers to and from the aligned operand window. -/
theorem result_safe (b : Bool) (h : bulkOnly job) :
    weave i (visible (narrowRow o r job) seen) (Slot.box resultSlot b) =
      i.center.old.narrow (Slot.box resultSlot b) :=
  isolated i o r seen job _ (by cases b <;> decide) (by cases b <;> decide) h

end Gacs.Paper.Uniform.Live
