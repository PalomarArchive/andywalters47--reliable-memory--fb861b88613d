module

public import Gacs.Paper.Uniform.LiveCallerPlate

/-! §19.11. Resolve a Process request on a member with an arbitrary old
non-Wipe command. Four scalar registers agree with the systematic projection
even inside the distributed encoding windows. The vote registers need not. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Caller
open Twelve Thirteen Seventeen Template Systematic
open scoped Classical Template.Eval Control
noncomputable section
variable {s : Level} {p : Access.Plan} {i : Ten.Input View}

namespace Panel
open Parity Parity.Pulse Parity.Pulse.BusRun Twenty
open Systematic.ReadBack
variable (w : Visit) {a b : ℕ} (c : Command w.s a b) (update : Bool) (t : ℕ)
variable {k r : ℕ}

def work := if t < w.refreshCost then w.repair update t else w.after c (t-w.refreshCost)

theorem projection : Proc.acts (work w c update t) (Proc.effect (Proc.event w t)) := by
  unfold work Proc.event
  split
  · exact Proc.refresh _ _ _
  apply Proc.after

theorem options : Scalar.Regular (work w c update t) ∨ ∃ (j : Fin 3) (n : ℕ),
    work w c update t = w.comp false resultSlot (Slot.vote j.val) n := by
  unfold work
  split
  · exact .inl (Scalar.repairing _ _ _)
  let u := t-w.refreshCost
  by_cases f : u < 3*w.passCost
  · let j := u / w.passCost
    have jl : j < 3 := (Nat.div_lt_iff_lt_mul (ReadBack.positive w)).mpr f
    change Scalar.Regular (w.after c u) ∨ ∃ (_ : Fin 3) (_ : ℕ), w.after c u = _
    rw [Visit.after,ite_eq_left f]
    rcases Scalar.passCases w c j (u%w.passCost) with z|⟨n,z⟩
    · exact .inl z
    exact .inr ⟨⟨j,jl⟩,n,z⟩
  exact .inl (Scalar.pastCases w c u (le_of_not_gt f))

theorem priorMirror (pos : Desk.Wave.inside w.s w.addr) (ok : Height.Scale w.s.plan r)
    (h : Scalar.core k) :
    Warp.sibling (Scalar.selectedRow (work w c update t) Syntax.program)
      (Scalar.selectedRow (work w c update t) wires) k := by
  rcases options w c update t with reg|⟨j,z,e⟩
  · unfold Scalar.selectedRow
    cases g : (work w c update t).pending with
    | none => exact ⟨rfl,rfl⟩
    | some u =>
      simp only [Option.map_some,Option.getD_some,(reg u g).1]
      exact ⟨rfl,rfl⟩
  let U := Need.mk w.s w.addr z .complement false (whole resultSlot) (whole (Slot.vote j.val))
  have off : Warp.away k (Slot.vote j.val) := by
    unfold Warp.away;rcases h with rfl|rfl|rfl|rfl <;> fin_cases j <;> decide
  have br := Scalar.encoder w (whole resultSlot) .complement (Slot.vote j.val) z pos ok
    (.inl rfl) (Or.inl (by unfold Slot.vote;omega)) off U rfl
  have d : k ≠ 2*Slot.vote j.val := off.2.2.1
  have b : clearAt (scalarJob U (wires U).narrow) k := by
    change clearAt (({} : Orders).act (2*Slot.vote j.val) (.copy (none,50))) _
    exact ⟨rfl,rfl,by simp only [Orders.act,ite_eq_right d]⟩
  rw [e]
  exact ⟨br.2.1.trans b.2.1.symm,br.2.2.trans b.2.2.symm⟩

/-- The corrected request paths and the parity writer agree on the four
Process registers. Temporary decoder cells are allowed to differ. -/
theorem mirror (pos : Desk.Wave.inside w.s w.addr) (ok : Height.Scale w.s.plan r)
    (h : Scalar.core k) :
    Warp.sibling (Scalar.selectedRow (work w c update t) Recover.Receiver.program)
      (Scalar.selectedRow (work w c update t) wires) k := by
  have a : Recover.Receiver.Only (work w c update t) := by
    unfold work
    split
    · apply Recover.Receiver.repairing
    apply Recover.Receiver.afterOnly
  have x := Recover.Receiver.siblings a h
  have y := priorMirror w c update t pos ok h
  exact ⟨x.1.trans y.1,x.2.trans y.2⟩

end Panel

end
end Gacs.Paper.Uniform.Live.Caller

