module

public import Gacs.Paper.Uniform.LiveParitySegment

/-! §19.1. One weight job per W-column stripe. Positions are
arithmetic in the site address and the global spread. The lane
permutation is used only to identify that stripe's old symbol. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}


abbrev Permute := ℕ → ℕ → ℕ

def group (W P n z src : ℕ) (e : Permute) : Job := fun r i =>
  let row := i/W
  let label := row/P
  if label < n+8 then jobs W (weightOps W n z (e label (row%P)) src) r (i%W)
  else {}

variable {x : Trace} {N P src g z : ℕ} {e : Permute}

theorem group_at (v : 0 < w) (h : i < w) (l : j < P) (u : g < n+8)
    (r src z : ℕ) (e : Permute) :
    group w P n z src e r (j*w+g*(P*w)+i) =
      jobs w (weightOps w n z (e g j) src) r i := by
  have a : j*w+g*(P*w)+i = w*(P*g+j)+i := by ring
  rw [group]
  simp only [a,Nat.mul_add_div v,Nat.mul_add_mod,Nat.div_eq_of_lt h,Nat.add_zero,
    Nat.mod_eq_of_lt h,Nat.mul_add_div (show 0<P by omega),Nat.div_eq_of_lt l,
    Nat.mod_eq_of_lt l,ite_eq_left u]

theorem blocks_fit {g : ℕ} (h : g < n+8) (l : j < P) (w : ℕ)
    (room : (n+8)*(P*w) ≤ N) :
    j*w+g*(P*w)+w ≤ N := by
  have a : (g+1)*(P*w) ≤ N := (Nat.mul_le_mul_right _ h).trans room
  have b : (j+1)*w ≤ P*w := Nat.mul_le_mul_right w l
  rw [Nat.succ_mul] at a b
  omega

theorem group_weight {z : Check}
    (p : Plays N x t (charge (RS.width d)) (group (RS.width d) P n z src e))
    (l : j < P) (u : g < n+8) (room : (n+8)*(P*RS.width d) ≤ N) :
    Weight d (window x (j*RS.width d+g*(P*RS.width d))) t n z (e g j) src := by
  apply weight_in p (blocks_fit u l _ room)
  intro r i a
  exact group_at (by omega) a l u r src z e

theorem strip_value {z : Check}
    (p : Plays N x t (charge (RS.width d)) (group (RS.width d) P n z src e))
    (l : j < P) (u : g < n+8) (room : (n+8)*(P*RS.width d) ≤ N)
    (free : Static src) :
    strip d x (t+charge (RS.width d)) contribution (j*RS.width d) (P*RS.width d) g =
      portion n z (e g j) (strip d x t src (j*RS.width d) (P*RS.width d) g) := by
  have h := gathered (group_weight p l u room) free
  have eq : ∀ t k, sheet d (window x (j*RS.width d+g*(P*RS.width d))) t k =
      strip d x t k (j*RS.width d) (P*RS.width d) g := by
    intro t k
    funext i
    unfold sheet window strip
    rw [Nat.add_right_comm]
  rw [eq,eq] at h
  exact h


end
end Gacs.Paper.Uniform.Live.Parity

