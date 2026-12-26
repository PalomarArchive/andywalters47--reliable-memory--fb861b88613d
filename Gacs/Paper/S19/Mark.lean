module

public import Gacs.Paper.S19.Packet

/-! Consumer F, the §10 simulation damage
bit in 19.5. Deleting only whole islands
disjoint from the startup band can look
forward. It still preserves constant
values between integer rows, as any two
marks at one site during that row are
linked at the upper scale. -/

@[expose] public section

namespace Gacs.Paper.Nineteen

open MeasureTheory Eleven SelfOrg Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable (s : Level) (L : Layer) (h : History ℤ L.S)

def bigDamage :=
  Ten.boot (Eleven.size s.plan.large s.n) (Eleven.size s.plan.large (s.n+1))
    (Ten.damage L.L.bad h)

def marked (x : ℤ) (t : Time) := Ten.point x t ∈ bigDamage s L h

/-- Within a held row any two positions
of a fixed site are strictly closer than
five upper periods in physical time. -/
theorem linked_row (x : ℤ) {r t : Time} (e : ⌊r⌋₊ = ⌊t⌋₊) :
    Ten.link (Eleven.size s.plan.large (s.n+1)) (Ten.point x r) (Ten.point x t) := by
  have g := (scales_pos s.plan.large (s.n+1))
  have p : (1:ℝ) ≤ upper s.plan.R (s.n+1) := by exact_mod_cast g.2.2
  have i := NNReal.coe_le_coe.mpr (Nat.floor_le (show 0 ≤ r from zero_le))
  have j := NNReal.coe_lt_coe.mpr (Nat.lt_floor_add_one r)
  have k := NNReal.coe_le_coe.mpr (Nat.floor_le (show 0 ≤ t from zero_le))
  have l := NNReal.coe_lt_coe.mpr (Nat.lt_floor_add_one t)
  rw [e] at i j
  simp only [Ten.link,Restore.near,Eleven.size,Ten.within,Ten.point,sub_self,Ten.grip]
  push_cast at i j k l
  exact ⟨by have := g.1; constructor <;> positivity,by constructor <;> linarith⟩

/-- A mark which survives the deletion
of islands survives on the entire row
segment carrying the same faulty state. -/
theorem same_row (d : discrete h) (x : ℤ) {r t : Time}
    (e : ⌊r⌋₊ = ⌊t⌋₊) (k : marked s L h x r) : marked s L h x t := by
  have g : Ten.point x t ∈ Ten.damage L.L.bad h := by
    rw [Ten.damage_iff,d x t,← e,← d x r,← Ten.damage_iff]
    exact k.1
  by_contra cut
  exact Ten.linkedDeletion _ _ _ _ _ g cut (linked_row s x e.symm) k

/-- The real upper damage test at
any date equals the integer-row test.
This is the precise mark, without a
rounding exception at the endpoint. -/
theorem marker (d : discrete h) (x : ℤ) (t : Time) :
    marked s L h x t ↔ marked s L h x ⌊t⌋₊ :=
  ⟨same_row s L h d x (Nat.floor_natCast _).symm,same_row s L h d x (Nat.floor_natCast _)⟩

end
end Gacs.Paper.Nineteen
