module

public import Gacs.Paper.S15.Charge

/-! One-step ordinary age estimate needed
in the proof of 15.12. A backward cut has
a signed difference of only minus one. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level}

def reverseCut (x y : Age s) := x.val = 0 ∧ y.val = s.U-1

/-- Unit modular variation gives the
ordinary upper bound unless the step goes
from age zero to the last age. -/
theorem ordinary_upper {x y : Age s} (h : |offset x y| ≤ 1) :
    y.val ≤ x.val+1 ∨ reverseCut x y := by
  have g := long_age s
  have : NeZero s.U := ⟨by omega⟩
  have z : ((offset x y:ℤ):ZMod s.U) =
      (y.val:ZMod s.U) - (x.val:ZMod s.U) := (Eight.representative _).2.2
  rw [abs_le] at h
  have c := x.isLt
  have d := y.isLt
  by_cases e : offset x y = -1
  · rw [e,Int.cast_neg,Int.cast_one,eq_sub_iff_add_eq] at z
    have p : ((y.val+1:ℕ):ZMod s.U) = x.val := by
      rw [Nat.cast_succ,← z]; ring
    have k := congrArg ZMod.val p
    rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt c] at k
    by_cases b : y.val+1 < s.U
    · rw [Nat.mod_eq_of_lt b] at k
      exact Or.inl (by omega)
    rw [show y.val+1 = s.U by omega,Nat.mod_self] at k
    exact Or.inr ⟨k.symm,by omega⟩
  by_cases l : offset x y = 0
  · rw [(offset_zero _ _).mp l]
    exact Or.inl (by omega)
  have f : offset x y = 1 := by omega
  rw [f,Int.cast_one,eq_sub_iff_add_eq] at z
  have p : ((1+x.val:ℕ):ZMod s.U) = y.val := by rw [Nat.cast_add,Nat.cast_one,z]
  have k := congrArg ZMod.val p
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt d] at k
  exact Or.inl (k.ge.trans ((Nat.mod_le _ _).trans (Nat.add_comm _ _).le))

/-- Among 13.3, 14.23 and the age reset
in 19.12, only a negative synchronization
could supply a backward cut. -/
theorem sync_only {x y : Cell s} (h : writesAge x y) (k : reverseCut x.age y.age) :
    ∃ u d j, (u : Ten.Input (Cell s)).center = x ∧ syncRequest u d j ∧
      toNeighbor u j < 0 ∧ y.age = (healSync u d).age := by
  have c := long_age s
  obtain ⟨a,b⟩ := k
  rcases h with f|⟨u,w,rfl,e⟩|⟨u,d,rfl,e⟩|⟨p,_⟩
  · rw [f] at b; omega
  · rw [e] at b
    have v := march_amount u w
    omega
  · have r : ∃ j, syncRequest u d j := by
      by_contra! m
      rw [e] at b
      simp [healSync,syncAge,m] at b
      omega
    obtain ⟨j,r⟩ := r
    refine ⟨u,d,j,rfl,r,?_,e⟩
    have q := (cut_offset b a).2
    rw [e,selected_sync u d j r,adjusted] at q
    exact Int.sign_eq_neg_one_iff_neg.mp q
  omega

end
end Gacs.Paper.Fifteen
