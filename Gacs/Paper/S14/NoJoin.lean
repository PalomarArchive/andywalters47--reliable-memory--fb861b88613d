module

public import Gacs.Paper.S14.Anchor

/-! The pinned age at the end and the unaffected
interior are incompatible with a domain throughout
the claimed 2Δ steps. This test precedes any purge
of the one-cell fragment. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable (s : Level) (n : ℕ) (i : ℤ)

/-- Sites on the left and the altered first
member have age one throughout the projection. -/
theorem anchor_one (l : i ≤ 0) :
    (afterHit s n i).cell.age = early s true := by
  induction n generalizing i with
  | zero => simp [afterHit,oneAge,l]
  | succ n ih =>
    let u := cleanObserve (afterHit s n) i
    let d := (afterHit s n i).depth
    have e : healSync u d = u.center := by
      by_cases p : i = 0
      · apply anchor_fixed u d
        · subst i; exact one_left s n
        · exact (ih (i+sign false) (by simp [sign]; omega)).trans (ih i l).symm
      apply equal_ages
      intro j
      exact (ih (i+sign j) (by cases j <;> simp [sign] <;> omega)).trans (ih i l).symm
    change (healSync u d).age = _
    rw [e]
    exact ih i l

/-- After n observations the unaltered right
tail starting strictly past n still has age zero. -/
theorem far_zero (l : (n:ℤ) < i) :
    (afterHit s n i).cell.age = early s false := by
  induction n generalizing i with
  | zero =>
    simp [afterHit,oneAge,show ¬i ≤ 0 by omega]
  | succ n ih =>
    let u := cleanObserve (afterHit s n) i
    let d := (afterHit s n i).depth
    have e : healSync u d = u.center := equal_ages u d (fun j =>
      (ih (i+sign j) (by cases j <;> simp [sign] <;> omega)).trans
        (ih i (by omega)).symm)
    change (healSync u d).age = _
    rw [e]
    exact ih i (by omega)

def hitColony (i : ℕ) := (afterHit s n i).cell

/-- For a domain the first n+2 cells would
all have age one by (13.2) since each successive
site is closer to the center. -/
theorem would_have_one (l : n ≤ 2*delta)
    (d : domain true (hitColony s n) (n+2)) (j : ℕ) (h : j ≤ n+1) :
    (hitColony s n j).age.val = 1 := by
  have p := (stages s).1
  norm_num [delta] at l
  have k : ∀ i ≤ n+1, centerDist (hitColony s n i) = center s - i := by
    intro i t
    unfold centerDist hitColony
    rw [(end_position s n i).1]
    unfold residueAt center
    rw [Int.emod_eq_of_lt (by omega) (by omega),abs_of_nonpos (by omega)]
    omega
  induction j with
  | zero =>
    change (afterHit s n 0).cell.age.val = 1
    rw [anchor_one _ _ _ le_rfl]; rfl
  | succ j ih =>
    have e := ih (by omega)
    have b := (link_facts _ _ _ (d.2 j (by omega))).1
    have q : (hitColony s n (j+1)).age.val ≤ 1 := binary_age _ _ _
    have r := stages s
    simp only [consistentTime,common,straddle,ahead,layer,cutPair,k j (by omega),k (j+1) h] at b
    omega

/-- The 2Δ-step bound fails for this single
end lesion under the three projected rules. There
is no domain even on the first n+2 cells, and so
there is none on the entire colony. -/
theorem deadline (l : n ≤ 2*delta) :
    ¬domain true (hitColony s n) (n+2) ∧ ¬domain true (hitColony s n) s.Q := by
  have a : ¬domain true (hitColony s n) (n+2) := by
    intro d
    have k := would_have_one s n l d (n+1) le_rfl
    have e : (hitColony s n (n+1)).age = early s false :=
      far_zero s n (n+1:ℕ) (by omega)
    rw [e] at k
    exact (by decide : (0:ℕ) ≠ 1) k
  have g := (stages s).1
  norm_num [delta] at l
  exact ⟨a,fun d => a ⟨fun i h => d.1 i (by omega),fun i h => d.2 i (by omega)⟩⟩

end
end Gacs.Paper.Fourteen
