module

public import Gacs.Paper.Uniform.FixedTable

/-! I → §19.5. Reserve a fixed low part of the utility
word for the local computation state. Malformed words have
a total interpretation. The high part is separate storage. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template.Table
open Nine Twelve Frontier
open Strong (Word)
open scoped Classical
noncomputable section

variable (α : Type) [Fintype α]
def size := Nat.clog 2 (Fintype.card α)
def radix := 2^size α
theorem space : Fintype.card α ≤ radix α := Nat.le_pow_clog (by decide) _
theorem positive : 0 < radix α := by unfold radix; positivity
def high (v : ℕ) := v / radix α

variable [Nonempty α]
def low (v : ℕ) : α :=
  (Fintype.equivFin α).symm ⟨(v % radix α) % Fintype.card α,Nat.mod_lt _ Fintype.card_pos⟩

theorem read_low (v : ℕ) : idx (low α v) = (v % radix α) % Fintype.card α := by
  simp [idx,low]

variable {α}
def join (u : α) (v : ℕ) := idx u + radix α * v

omit [Nonempty α] in
theorem idx_lt (u : α) : idx u < radix α :=
  (Fintype.equivFin α u).isLt.trans_le (space α)

theorem first (u : α) (v : ℕ) : low α (join u v) = u := by
  rw [← eq_iff,read_low,join,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (idx_lt _)]
  exact Nat.mod_eq_of_lt (Fintype.equivFin α u).isLt

omit [Nonempty α] in
theorem last (u : α) (v : ℕ) : high α (join u v) = v := by
  rw [high,join,Nat.add_mul_div_left _ _ (positive α),Nat.div_eq_of_lt (idx_lt _),zero_add]

omit [Nonempty α] in
theorem fits (u : α) {a v : ℕ} (h : size α ≤ a) (p : v < 2^(a - size α)) :
    join u v < 2^a := by
  have t := Nat.mul_le_mul_left (radix α) p
  change radix α * (v+1) ≤ _ at t
  rw [Nat.mul_succ,radix,← pow_add,Nat.add_sub_of_le h] at t
  have b := idx_lt u
  unfold join
  unfold radix at *
  omega

omit [Nonempty α] in
theorem tail_fits {a v : ℕ} (h : size α ≤ a) (p : v < 2^a) :
    high α v < 2^(a - size α) := by
  rw [high,Nat.div_lt_iff_lt_mul (positive α),radix,← pow_add,Nat.sub_add_cancel h]
  exact p

variable {d : ℕ} {f : Sample → ℕ} {g : Sample → α}

def digit (v : Num (d+1) f) : Wire (d+3) (fun x => low α (f x)) :=
  ((v.mod (Num.lit (radix α))).mod (Num.lit (Fintype.card α))).rename
    (fun x => (read_low α (f x)).symm)

omit [Nonempty α] in
def joined (u : Wire (d+2) g) (v : Num (d+1) f) : Num (d+3) (fun x => join (g x) (f x)) :=
  u.add ((Num.lit (radix α)).mul v)

end
end Gacs.Paper.Uniform.Template.Table
