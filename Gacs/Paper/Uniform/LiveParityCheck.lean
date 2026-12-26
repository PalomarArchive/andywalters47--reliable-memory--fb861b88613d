module

public import Gacs.Paper.Uniform.LiveParityPortion
public import Gacs.Paper.Uniform.LiveProduct

/-! §19.1. Accumulating the lane contributions in physical
rather than logical order produces the same parity bit. This
holds for an arbitrary common layout and its lane permutations. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}


abbrev Roll (n : ℕ) := Equiv.Perm (Fin (n+2*4))

theorem check (z : Check) (E : Roll n) (a : Fin n → Wire.Row d)
    (b : Fin (n+2*4) → Wire.Row d)
    (eq : ∀ i : Fin n, b (E (Fin.castAdd (2*4) i)) = a i) :
    Wire.total (fun k => portion n z (E.symm k) (b k)) = Wire.checks 4 a z := by
  apply Wire.injective d
  rw [Wire.value_total,← Equiv.sum_comp E,Fin.sum_univ_add,Wire.checks,Wire.table_id]
  have nul : ∀ i : Check, Wire.value
      (portion n z (E.symm (E (Fin.natAdd n i))) (b (E (Fin.natAdd n i)))) = 0 := by
    intro i
    rw [E.symm_apply_apply,Fin.val_natAdd,portion,ite_eq_right (by omega),
      Wire.value_mul,Wire.value_mul,Wire.value_blank,zero_mul,zero_mul]
  rw [Finset.sum_eq_zero (fun i _ => nul i),add_zero]
  simp only [Wire.cache_id,Wire.value_mul,Wire.value_total,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [E.symm_apply_apply,Fin.val_castAdd,portion,ite_eq_left i.isLt,eq i,
    Wire.value_mul,Wire.value_mul]

theorem packet {b : ℕ} (E : Stripes.Place n 4 b)
    (room : n+2*4+1 ≤ 2^RS.width d) (a : Block (Stripes.Row b d) n)
    (j : Fin b) (z : Check) (v : Fin (n+2*4) → Wire.Row d)
    (eq : ∀ i : Fin n, v (E j (Fin.castAdd (2*4) i)) = Stripes.split a j i) :
    Wire.total (fun k => portion n z ((E j).symm k) (v k)) =
      Stripes.lane E ((Stripes.code d E room).encode a) j (Fin.natAdd n z) := by
  rw [check z (E j) (Stripes.split a j) v eq]
  change _ = Stripes.lane E (Stripes.encode d E room a) j _
  rw [Stripes.encode,Stripes.lane_parallel,← Wire.encode_exact room,Wire.encode,
    Fin.append_right]


end
end Gacs.Paper.Uniform.Live.Parity

