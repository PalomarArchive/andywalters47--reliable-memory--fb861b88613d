module

public import Gacs.Paper.Uniform.LiveParityCoeff

/-! §19.1. Fermat inversion by the fixed doubling ladder
of Wire.reciprocal. This schedule never branches on the input
field element. It includes the zero input. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}


def numerator := 87
def denominator := 88
def inverse := 89
def weighted := 90
def contribution := 91

def reciprocalOps : ListAt := fun r =>
  if r = 0 then ⟨constant single,constant single,inverse⟩
  else if r%2 = 1 then ⟨fromSlot inverse,fromSlot inverse,inverse⟩
  else ⟨fromSlot inverse,fromSlot denominator,inverse⟩

theorem rec_dest (r : ℕ) : (reciprocalOps r).dest = inverse := by
  unfold reciprocalOps
  split_ifs <;> rfl

variable {x : Trace} (p : Runs (RS.width d) x t (2*RS.width d) reciprocalOps)
include p

theorem rec_basis : sheet d x (cut (RS.width d) t 1) inverse = Wire.mark d 0 := by
  have h := Wire.size d
  have l := takeJob p (show 0 < 2*RS.width d by omega)
  rw [reciprocalOps,ite_eq_left rfl] at l
  have e : sheet d x (cut (RS.width d) t 0 + cost (RS.width d)) inverse =
      Wire.mul (Wire.mark d 0) (Wire.mark d 0) :=
    changed l (by decide) (observed_constant (fun _ => rfl)) (observed_constant (fun _ => rfl))
  rw [← cut_next] at e
  apply Wire.injective
  rw [show 1 = 0+1 by rfl,e,Wire.value_mul,Wire.one,one_mul]

theorem square (h : k < RS.width d) :
    sheet d x (cut (RS.width d) t (2*k+1+1)) inverse =
    Wire.mul (sheet d x (cut (RS.width d) t (2*k+1)) inverse)
      (sheet d x (cut (RS.width d) t (2*k+1)) inverse) := by
  have q := takeJob p (show 2*k+1 < 2*RS.width d by omega)
  rw [reciprocalOps,ite_eq_right (by omega),ite_eq_left (by omega)] at q
  rw [cut_next _ _ (2*k+1)]
  exact changed q (by decide) (observed_slot _ _ _ _) (available_slot q (by decide) (by decide))

theorem rec_word (h : k < RS.width d) :
    sheet d x (cut (RS.width d) t (2*k+1)) inverse =
      Wire.ladder (sheet d x t denominator) k := by
  induction k with
  | zero => exact rec_basis p
  | succ k ih =>
    have q := takeJob p (show 2*(k+1) < 2*RS.width d by omega)
    rw [reciprocalOps,ite_eq_right (by omega),ite_eq_right (by omega)] at q
    have prev : Runs (RS.width d) x t (2*(k+1)) reciprocalOps := fun z b =>
      p z (b.trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h.le)))
    have same := unchanged prev (k:=denominator) (by unfold Keeps;decide) (by
      intro i _; rw [rec_dest];decide)
    rw [cut_next _ _ (2*(k+1))]
    have v := changed q (by decide) (observed_slot _ _ _ _)
      (available_slot (k:=denominator) q (by decide) (by decide))
    dsimp only at v
    rw [v,same,show 2*(k+1) = 2*k+1+1 by omega,square p (by omega : k < RS.width d),
      ih (by omega),Wire.ladder]

theorem invert :
    sheet d x (cut (RS.width d) t (2*RS.width d)) inverse =
      Wire.reciprocal (sheet d x t denominator) := by
  have k := Wire.size d
  have h : RS.width d - 1 < RS.width d := by omega
  rw [show 2*RS.width d = 2*(RS.width d-1)+1+1 by omega,square p h,rec_word p h]
  rfl


end
end Gacs.Paper.Uniform.Live.Parity

