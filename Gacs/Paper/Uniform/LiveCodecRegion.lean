module

public import Gacs.Paper.Uniform.LiveCodecDiscipline

/-! §19.1. Below the arithmetic work bank a generated operation can write only the selected output slot. This bound is structural and does not assume a legal packet. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}


namespace Electrical
open Parity

theorem free {dst : ℕ} {f : Bool} (_h : k < 40) (d : k ≠ dst) (b : Bool) :
    Slot.box k b ≠ Slot.box dst f := by rw [Ne,Mail.equality];tauto

theorem fixed {A : Parity.Shape} {lo : ℕ} {y : Orders} (n l : ℕ)
    (active : k < 80) (x : k ≠ lo) (z : k ≠ A.dst) (w : Pulse.BusRun.clearAt y k) :
    Pulse.BusRun.clearAt (Syntax.execute A lo n l y) k := by
  unfold Syntax.execute
  split
  · exact w
  dsimp only
  split
  next h =>
    have e := localGate A lo (Syntax.stamp A.N n/3) l
    refine ⟨e.1,e.2.2 k,?_⟩
    have g : Shape.Safe k := by
      simp only [Parity.Shape.Safe,Parity.vacant,Slot.boxes,Parity.left,Parity.result,Parity.held,Parity.ready]
      omega
    unfold Shape.phase thenJob
    split
    · exact Parity.other _ x
    exact Shape.off g (Or.inl z) _ (by unfold Shape.duration at h;omega)
  exact ⟨rfl,rfl,rfl⟩

theorem off (U : Need) (small : k < 40) (e : k ≠ U.output.slot) (b : Bool) :
    Pulse.BusRun.clearAt (wires U).wide (Slot.box k b) := by
  let l := Slot.box k b
  have f : l ≠ Slot.box U.output.slot false := free small e b
  have y : l ≠ Slot.box U.output.slot true := free small e b
  change Pulse.BusRun.clearAt (ribbon U) l
  unfold ribbon
  dsimp only
  split_ifs <;> simp [Pulse.BusRun.clearAt,Orders.pair,Orders.take,Orders.constant,
    Orders.act,f,y]

theorem apart (U : Need) (small : k < 40) (e : k ≠ U.output.slot) (b : Bool) :
    Pulse.BusRun.clearAt (Syntax.program U).wide (Slot.box k b) := by
  let l := Slot.box k b
  have a : l < 80 := by unfold l Slot.box;cases b <;> simp <;> omega
  have u : l ≠ Live.low U.output.slot := free small e b
  have g : l ≠ Live.high U.output.slot := free small e b
  have base : Pulse.BusRun.clearAt (ribbon U) l := off U small e b
  change Pulse.BusRun.clearAt (Syntax.broad U) l
  rw [Syntax.broad]
  split
  · exact base
  split
  · apply fixed _ _ a u g
    exact ⟨rfl,rfl,Parity.other _ (show l ≠ Header.prepared by unfold Header.prepared;omega)⟩
  split
  · exact fixed _ _ a u g ⟨rfl,rfl,rfl⟩
  exact base

end Electrical


end
end Gacs.Paper.Uniform.Live.Systematic

