module

public import Gacs.Paper.Uniform.LiveParitySent
public import Gacs.Paper.Uniform.LiveRibbonQuiet

/-! §19.1. The generated checks never consume the Pl-post and Pl-get lines and never use a transfer order. This holds on arbitrary clock and address operands, even outside a valid input. -/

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
def localOnly (f : Job) := ∀ z i, Pulse.plain (f z i)

theorem act (a : ℕ) (q : Act) : Pulse.plain (Parity.write a q) :=
  ⟨rfl,rfl,fun _ => rfl⟩

theorem times (w : ℕ) : localOnly (Parity.product w) := by
  intro z i
  unfold Parity.product
  split
  · apply act
  dsimp only
  unfold Parity.pair
  split_ifs <;> exact ⟨rfl,rfl,fun _ => rfl⟩

theorem invocation (w : ℕ) (g : Parity.Inputs) : localOnly (invoke w g) := by
  intro z i
  unfold invoke
  split
  · apply act
  split
  · apply act
  split
  · exact times _ _ _
  apply act

theorem subgroup (W P n z src : ℕ) (e : Permute) : localOnly (group W P n z src e) := by
  intro r i
  unfold Parity.group
  dsimp only
  split
  · exact invocation _ _ _ _
  exact ⟨rfl,rfl,fun _ => rfl⟩

theorem flow (N src : ℕ) (dir : Bool) (a : Parity.Choice) :
    localOnly (sweep N src dir a) := by
  intro r i;unfold sweep;dsimp only;split_ifs <;> apply act

theorem normalized (N src : ℕ) (f : MapAt) : localOnly (normalize N src f) := by
  intro r i;unfold Parity.normalize;split <;> exact flow _ _ _ _ _ _

theorem reduced (N W P n z src : ℕ) (e : Permute) : localOnly (reduce N W P n z src e) := by
  intro r i;unfold reduce;split
  · exact subgroup _ _ _ _ _ _ _ _
  exact flow _ _ _ _ _ _

theorem chain {f g : Job} (a : localOnly f) (b : localOnly g) :
    localOnly (thenJob n f g) := by
  intro r i;unfold thenJob;split
  · exact a _ _
  exact b _ _

theorem moving (src dst : ℕ) : localOnly (Parity.place src dst) :=
  fun _ _ => act _ _

theorem localGate (a : Parity.Shape) (lo : ℕ) : localOnly (a.phase lo) := by
  apply chain (moving _ _)
  apply chain (chain (normalized _ _ _) (moving _ _))
  intro r i
  unfold Shape.stage
  suffices ∀ z, localOnly (a.row z) from this _ _ _
  intro z
  apply chain (chain (reduced _ _ _ _ _ _ _) (moving _ _))
  apply chain (normalized _ _ _)
  intro r i
  unfold Shape.unload
  split
  · apply act
  exact ⟨rfl,rfl,fun _ => rfl⟩

end Electrical


end
end Gacs.Paper.Uniform.Live.Systematic

