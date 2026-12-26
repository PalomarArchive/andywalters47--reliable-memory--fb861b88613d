module

public import Gacs.Paper.S10.Prohibitions

/-! The exact computation guards at arbitrary levels as
measurable events on the discrete path space. -/

@[expose] public section

namespace Gacs.Paper.Ten

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

open Seven (Paths MarkedRule Det Rand attach timeMark fair)
open Gacs.Strong (Word Triple Table line localRow)
variable {q : ℕ}


variable {S D : Type} (L : Alphabet S D) {B : ℕ} (b : 0 < B)
    {T : Time} (p : 0 < T) (x : ℤ) (a : Time) (j : Bool)

/-- The computation interval always has positive width. -/
theorem width_positive {B : ℕ} (h : 0 < B) (x : ℤ) (j : Bool) : lo B x j < hi B x j :=
  (center_in h x j).1.trans_lt (center_in h x j).2

def guardSize (b : 0 < B) (p : 0 < T) (x : ℤ) (j : Bool) : Size :=
  ⟨(hi B x j-lo B x j).toNat,5*T,
    by have := width_positive b x j; omega,
    mul_pos (by norm_num) (NNReal.coe_pos.mpr p)⟩

def anchor (B : ℕ) (T : Time) (x : ℤ) (a : Time) (j : Bool) :=
  (lo B x j,-((a:ℝ)+3*T))

/-- V with this size and anchor is precisely the nominal
rectangle of the protection test at every physical date. -/
theorem in_guard (y : ℤ) (u : Time) :
    point y u ∈ V (guardSize b p x j) (anchor B T x a j) ↔
      y ∈ I B x j ∧ active T a u := by
  have e := (width_positive b x j).le
  simp only [V,Set.mem_ofPred_eq,Restore.slab,point,guardSize,anchor,run,I,Set.mem_Ico,
    active,Int.toNat_of_nonneg (sub_nonneg.mpr e),← NNReal.coe_lt_coe,← NNReal.coe_le_coe]
  push_cast
  constructor
  · rintro ⟨⟨l,r⟩,f,g⟩
    exact ⟨⟨l,by omega⟩,by linarith,by linarith⟩
  · rintro ⟨⟨l,r⟩,f,g⟩
    exact ⟨⟨l,by omega⟩,by linarith,by linarith⟩

include b p

/-- Computing a cleanliness guard requires asking exactly
whether the corresponding damage rectangle has no hit. -/
theorem clear_iff (h : History ℤ S) : clear L B T h x a j ↔
    ¬ hit (guardSize b p x j) (anchor B T x a j) (damage L.bad h) := by
  constructor
  · rintro f ⟨_,z,y,t,rfl,r⟩
    obtain ⟨l,u⟩ := (in_guard b p x a j y t).mp z
    exact f t u ⟨_,l,r⟩
  · rintro f t e ⟨y,l,r⟩
    exact f ⟨_,(in_guard b p x a j y t).mpr ⟨l,e⟩,(damage_iff ..).mpr r⟩

/-- A bounded spatial and temporal view of damage suffices
for measurability of all robust computation guards. -/
theorem clear_measurable {H : Seven.Paths q → History ℤ S} {r : ℤ} {t : ℝ}
    (v : View (fun w => damage L.bad (H w)) r t) :
    MeasurableSet {w | clear L B T (H w) x a j} := by
  simp only [clear_iff L b p x a j]
  exact (v.measurable _ _).compl

end
end Gacs.Paper.Ten
