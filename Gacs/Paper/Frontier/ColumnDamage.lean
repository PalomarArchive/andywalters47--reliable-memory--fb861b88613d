module

public import Gacs.Paper.Frontier.ReadLetter

/-! §19.5 → F. Count raw physical substitutions on the lower block. The
width of an entire header symbol exceeds an island, so two
21-column intervals affect at most two adjacent pairs. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open Eleven Twelve Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Parity
open Seventeen Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section
namespace Ribbon
open Parity.Height

variable {s : Level} {r : ℕ}


set_option maxRecDepth 3200
variable {p : Tower} {n : ℕ}
variable (ok : Scale p.plan r) (room : Room (p.lev n) r)

theorem one_pair {W k i u : ℕ} (w : 21 ≤ W) (fit : k < W)
    (lo : u ≤ W*i+k) (hi : W*i+k < u+21) : u/W ≤ i ∧ i < u/W+2 := by
  have pos : 0 < W := by omega
  have left : u/W < i+1 := by
    rw [Nat.div_lt_iff_lt_mul pos,Nat.add_mul,Nat.one_mul,Nat.mul_comm i]; omega
  refine ⟨by omega,?_⟩
  by_contra! hn
  have a := Nat.mul_le_mul_left W hn
  have b := Nat.mod_add_div u W
  have c := Nat.mod_lt u pos
  rw [Nat.mul_add,Nat.mul_two] at a
  omega

variable {v v' : Block (p.floor n).S (p.lev n).Q}

theorem at_damage (base : Fin 2 → ℕ)
    (hit : ∀ i, v i ≠ v' i → ∃ j, base j ≤ i.val ∧ i.val < base j + 21)
    (k : ℕ) (d : sites p n v k ≠ sites p n v' k) :
    ∃ j, base j ≤ k ∧ k < base j + 21 := by
  by_cases h : k < (p.lev n).Q
  · apply hit ⟨k,h⟩
    intro same
    apply d
    simp only [sites,dite_eq_left h,same]
  exact (d (by simp only [sites,dite_eq_right h])).elim

include ok in
theorem damaged_header (e : burst 21 2 v v') :
    burst 2 2 ((utilPacket p n ok).read v) ((utilPacket p n ok).read v') := by
  obtain ⟨base,bad⟩ := e
  let W := RS.width (degree (p.lev n) r)
  have w : 21 ≤ W := by
    dsimp only [W]
    rw [Height.width (p.lev n) ok]
    have := Height.few (p.lev n)
    omega
  refine ⟨fun j => base j/W,fun i diff => ?_⟩
  by_contra miss
  apply diff
  apply RS.Stripes.equal
  intro a
  dsimp only [utilPacket,Parity.Header.read]
  erw [RS.Stripes.stripe_bundle,RS.Stripes.stripe_bundle]
  funext k
  have agree : sites p n v (W*i.val+k.val) = sites p n v' (W*i.val+k.val) := by
    by_contra ne
    obtain ⟨j,x,y⟩ := at_damage base bad _ ne
    exact miss ⟨j,one_pair w k.isLt x y⟩
  dsimp only [narrowRows]
  dsimp only [W] at agree
  rw [agree]

end Ribbon
end
end Gacs.Paper.Frontier
