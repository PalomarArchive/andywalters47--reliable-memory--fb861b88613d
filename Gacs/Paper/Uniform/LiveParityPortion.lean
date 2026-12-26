module

public import Gacs.Paper.Uniform.LiveParityWeight

/-! §19.1. One actual old data row contributes its precise
term to the distributed Reed–Solomon check. Registers 80–91
suffice, and every other physical box survives this sequence. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}


variable {x : Trace} {q src : ℕ} {z : Check}

def portion (n : ℕ) (z : Check) (q : ℕ) (a : Wire.Row d) :=
  Wire.mul (Wire.mul (if q < n then a else Wire.blank d)
    (Wire.coeff n z (Wire.point d q)))
    (Wire.reciprocal (Wire.coeff n z (Wire.point d (n+z.val))))

def Static (k : ℕ) := (k < left ∨ contribution < k) ∧ k < Slot.boxes

variable (p : Weight d x t n z q src)
include p

theorem steady (e : Static k) (u : j ≤ work (RS.width d)) :
    sheet d x (cut (RS.width d) t j) k = sheet d x t k := by
  have short : Runs (RS.width d) x t j (weightOps (RS.width d) n z q src) :=
    fun r v => p r (v.trans_le (Nat.mul_le_mul_right _ u))
  obtain ⟨h,v⟩ := e
  apply unchanged short
  · unfold contribution at h
    exact ⟨h.imp_right (fun a => by unfold sum; omega),v⟩
  intro r _
  have a := register (RS.width d) n z q src r
  unfold numerator at a
  unfold left at h
  omega

theorem weighted_input (u : Static src) :
    sheet d x (cut (RS.width d) t (18 + 2*RS.width d + 1)) weighted =
      Wire.mul (if q < n then sheet d x t src else Wire.blank d)
        (Wire.coeff n z (Wire.point d q)) := by
  have h := takeJob (show Runs _ _ _ _ _ from p)
    (show 18+2*RS.width d < work (RS.width d) by unfold work;omega)
  rw [weightOps,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_left rfl] at h
  rw [cut_next,← frac_top p]
  refine changed h (by dsimp only;decide) ?_ (available_slot h (by decide) (by decide))
  dsimp only
  unfold raw
  split
  · rw [← steady p u (show 18+2*RS.width d ≤ work (RS.width d) by unfold work;omega)]
    exact observed_slot _ _ _ _
  exact observed_constant (fun _ => rfl)

theorem gathered (u : Static src) :
    sheet d x (t+charge (RS.width d)) contribution =
      portion n z q (sheet d x t src) := by
  have a := takeJob (show Runs _ _ _ _ _ from p)
    (show 18+2*RS.width d < work (RS.width d) by unfold work;omega)
  have b := takeJob (show Runs _ _ _ _ _ from p)
    (show 18+2*RS.width d+1 < work (RS.width d) by unfold work;omega)
  rw [weightOps,ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),ite_eq_left rfl] at a
  rw [weightOps,ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),ite_eq_right (by omega)] at b
  have h := changed b (by decide) (observed_slot _ _ _ _)
    (available_slot (k:=inverse) b (by decide) (by decide))
  dsimp only at h
  have kept : sheet d x (cut (RS.width d) t (18+2*RS.width d+1)) inverse =
      sheet d x (cut (RS.width d) t (18+2*RS.width d)) inverse := by
    rw [cut_next]
    funext i
    exact a.unchanged (by decide) i.isLt (fun _ _ =>
      cold (by unfold Keeps;decide) (by dsimp only;decide) _ _ _)
  rw [kept,weighted_input p u,frac_bottom p,← cut_next] at h
  exact h


end
end Gacs.Paper.Uniform.Live.Parity

