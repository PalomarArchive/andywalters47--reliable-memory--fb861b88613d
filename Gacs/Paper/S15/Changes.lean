module

public import Gacs.Paper.S15.Balance

/-! Age changes from 13.3, 14.23 and
19.12. This handles the signed step, before
address or time estimates are applied. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level}

open Ten (Input)

/-- One adjustment takes one modular
step in the sign of the offset, also for
ages at the endpoints. -/
theorem adjusted (x : Age s) (d : ℤ) : offset x (adjust x d) = d.sign := by
  have k := long_age s
  have : NeZero s.U := ⟨by omega⟩
  unfold Fourteen.offset adjust
  simp only [ZMod.natCast_zmod_val,add_sub_cancel_left]
  rcases lt_trichotomy d 0 with h|h|h
  · rw [Int.sign_eq_neg_one_of_neg h,Int.cast_neg,Int.cast_one]
    exact Eight.amod_neg_one k
  · rw [h,Int.sign_zero,Int.cast_zero]
    exact Eight.amod_zero _
  rw [Int.sign_eq_one_of_pos h,Int.cast_one]
  exact Eight.amod_one k

/-- Both possible synchronization calls
respect the unit step. Neither imposes a
delay on its own positive adjustment. -/
theorem sync_amount (u : Input (Cell s)) (d : Bool → Depth) :
    |offset u.center.age (healSync u d).age| ≤ 1 := by
  have k (a : ℤ) : |a.sign| ≤ 1 := by
    rcases lt_trichotomy a 0 with e|e|e
    · rw [Int.sign_eq_neg_one_of_neg e]; decide
    · rw [e]; decide
    rw [Int.sign_eq_one_of_pos e]; decide
  simp only [healSync,syncAge]
  split_ifs
  · rw [adjusted]; exact k _
  · rw [adjusted]; exact k _
  rw [(offset_zero _ _).mpr rfl]; decide

/-- One March invocation either preserves
age or increases it by one in the ordinary
integer order. -/
theorem march_amount (u : Input (Cell s)) (w : Counter p₁) :
    let y := (march u w).1
    offset u.center.age y.age = (y.age.val:ℤ)-u.center.age.val ∧
      0 ≤ offset u.center.age y.age ∧ offset u.center.age y.age ≤ 1 := by
  have k := long_age s
  have e : (march u w).1.age.val = u.center.age.val ∨
      (march u w).1.age.val = u.center.age.val+1 := by
    unfold march
    split
    · rename_i h
      exact Or.inr (plus_age h.2.2.1).1
    exact Or.inl rfl
  dsimp only
  rw [direct_offset _ _ (by omega) (by omega)]
  omega

def writesAge (x y : Cell s) :=
  y.age = x.age ∨
  (∃ u w, (u : Input (Cell s)).center = x ∧ y.age = (march u w).1.age) ∨
  (∃ u d, (u : Input (Cell s)).center = x ∧ y.age = (healSync u d).age) ∨
  (x.age.val = s.U-1 ∧ y.age.val = 0)

/-- All three named writers obey the
modular bound, together with an unchanged
age on other branches. -/
theorem writer_amount {x y : Cell s} (h : writesAge x y) :
    |offset x.age y.age| ≤ 1 := by
  rcases h with a|⟨u,w,rfl,e⟩|⟨u,d,rfl,e⟩|⟨a,b⟩
  · rw [a,(offset_zero _ _).mpr rfl]; decide
  · rw [e,abs_le]
    have q := (march_amount u w).2
    omega
  · rw [e]
    exact sync_amount u d
  rw [(cut_offset a b).1]; decide

end
end Gacs.Paper.Fifteen
