module

public import Gacs.Paper.Uniform.LiveResponse

/-! I → §§19.5–11. The exact input of the result encoder.
The final zero is the slot for the one later random overlay.
It is emitted by the actual rule. No command bit, input
adjacency or undischarged Cpt position contributes. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk
open Nine Template Frontier Access
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable (z : Sample)

def header (b : Word z.q) : Word (z.trailer+1) :=
  fun i => b ⟨i.val,by have := narrow_room z; omega⟩

private theorem prefixBits (a : Word z.q) (g : a ⟨z.trailer,by have := narrow_room z; omega⟩ = false) :
    header z a = Fin.append (Fin.append ((z.slots.bus z.bottom).controlOf a)
      ((z.slots.bus z.bottom).utilityOf a)) (fun _ : Fin 1 => false) := by
  funext i
  refine Fin.addCases (m := z.trailer) (n := 1) (fun j => ?_) (fun j => ?_) i
  · erw [Fin.append_left]
    refine Fin.addCases (m := Binary.width z.s) (n := z.slots.utility) (fun k => ?_) (fun k => ?_) j
    · erw [Fin.append_left]; rfl
    erw [Fin.append_right]; rfl
  erw [Fin.append_right]
  fin_cases j
  exact g

private theorem zero (w : Writer) :
    answer w z ⟨z.trailer,by have := narrow_room z; omega⟩ = false := by
  let a := w.rows calls
  let i : Fin z.q := ⟨z.trailer,by have := narrow_room z; omega⟩
  have e : Binary.width z.s ≤ i.val := Nat.le_add_right _ _
  have j : i.val < z.order := by have := narrow_room z; unfold i; simp only; omega
  change Boot.out a z i = _
  rw [Boot.outside a z i (.inr le_rfl),a.bits z i,ite_eq_right (Nat.not_lt.mpr e),
    ite_eq_right (Nat.lt_irrefl _),ite_eq_left j]

theorem information (w : Writer) (c : Table.clean z) :
    header z (answer w z) = narrow (s := z.bottom) (a := z.slots) (false,Table.output w z) := by
  rw [prefixBits _ _ (zero z w)]
  change Fin.append (Fin.append ((z.slots.bus z.bottom).controlOf (Boot.out (w.rows calls) z))
    ((z.slots.bus z.bottom).utilityOf (Boot.out (w.rows calls) z)))
    (fun _ : Fin 1 => false) = _
  rw [← (Table.executed w z c).1,← (Table.executed w z c).2]
  rfl

def execute (b : Word z.q) :=
  Twenty.execute ((z.slots.bus z.bottom).command b)
    (Twenty.bulk (Upper.alphabet z.s (Upper.aux z.bottom z.slots))
      (Upper.project z.bottom z.slots) z.data)

namespace Service
variable {z} {p : Plan} {m : ℕ} {v : Literal p m} {A : ℕ}
  (w : Service v z A) (j : Job v z) (h : Fabric.affordable A z.bottom z.slots.utility)
  (c : Table.clean z)
include j h c

theorem result : header z (display z (w.row w.last)) =
    narrow (s := z.bottom) (a := z.slots) (false,Table.output (machine v) z) :=
  (congrArg (header z) (w.output j h)).trans (information z _ c)

/-- Decoded specification, with the same old masked bulk
inputs. The distributed implementation of the wide command
is a separate obligation. -/
theorem command : execute z (display z (w.row w.last)) =
    Upper.project z.bottom z.slots (Table.output (machine v) z) :=
  (congrArg (execute z) (w.output j h)).trans
    ((machine v).correct calls z.bottom z.slots z.data c).symm

end Service
end
end Gacs.Paper.Uniform.Live.Desk

