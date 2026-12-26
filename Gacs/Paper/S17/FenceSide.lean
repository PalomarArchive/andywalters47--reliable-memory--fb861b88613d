module

public import Gacs.Paper.S17.FenceGrid

/-! §17.2. The physical grid excludes occupied member blockers in both raw half-strips. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground)
open Gap15 (Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t b : Time}
    {r : Rims s} {f : Gap15.Fields A} {z : Issuer s A.M} {p : Portal s A.M}

open Fifteen (atCell)
open Gap15 (near viewed belonging loadAt)
open Locus
variable {j : Bool} {n m K : ℕ} {o : ℤ} {u v c : Time} {I : Set ℤ}
namespace Fence
variable (w : Fence f I o K a c b)
include w

omit w in
/-- A positive integral number of pitches strictly less than
two is exactly one. -/
theorem one_pitch {d k B : ℤ} (life : 0 < d) (near : d < 2*B) (step : d = k*B) :
    d = B := by
  have pos : 0 < B := by omega
  have r : 0 < k := pos_of_mul_pos_left (step ▸ life) pos.le
  have l : k < 2 := lt_of_mul_lt_mul_right (step ▸ near) pos.le
  rw [show k = 1 by omega,one_mul] at step
  exact step

/-- A port strictly between the target and its next regular
pitch cannot contain a wrong or misaligned member. -/
theorem weak (guard : pass A I o K a c b) (kill : Purging A)
    (room : healSpan+2 ≤ K) (inside : Seventeen.baseAt A o n ∈ I)
    (k : strip (Seventeen.baseAt A o n) A.M.B j x)
    (late : c+5632*A.M.P.upper ≤ t) (end' : t ≤ b) :
    ¬member A x t := by
  intro mem
  obtain ⟨z,eq⟩ := w.offset guard kill room inside
    ((strip_radius k).le.trans (by omega)) late end' mem
  cases j
  · simp only [strip,Bool.false_eq_true,ite_false] at k
    have h := one_pitch (sub_pos.mpr k.2) (B:=(A.M.B:ℤ)) (by omega)
      (k:= -z) (by rw [neg_mul]; omega)
    omega
  simp only [strip,ite_true] at k
  have h := one_pitch (sub_pos.mpr k.1) (B:=(A.M.B:ℤ)) (by omega) eq
  omega

/-- Every member visible to a regular target across either
adjacent strip stands on the exact next pitch. -/
theorem next_pitch (guard : pass A I o K a c b) (kill : Purging A)
    (room : healSpan+2 ≤ K) (inside : Seventeen.baseAt A o n ∈ I)
    (k : Ten.nearSide A.M.B (Seventeen.baseAt A o n) j x)
    (late : c+5632*A.M.P.upper ≤ t) (end' : t ≤ b)
    (mem : member A x t) : x = Ten.shift (Seventeen.baseAt A o n) j A.M.B := by
  have close : |x-Seventeen.baseAt A o n| ≤ 2*(A.M.B:ℤ) := by
    cases j <;> simp [Ten.nearSide,abs_le] at k ⊢ <;> omega
  obtain ⟨z,eq⟩ := w.offset guard kill room inside close late end' mem
  cases j
  · simp only [Ten.nearSide,Ten.shift,Bool.false_eq_true,ite_false] at k ⊢
    have h := one_pitch (sub_pos.mpr k.2) (B:=(A.M.B:ℤ)) (by omega)
      (k:= -z) (by rw [neg_mul]; omega)
    omega
  simp only [Ten.nearSide,Ten.shift,ite_true] at k ⊢
  have h := one_pitch (sub_pos.mpr k.1) (B:=(A.M.B:ℤ)) (by omega) eq
  omega
end Fence

end
end Gacs.Paper.Seventeen
