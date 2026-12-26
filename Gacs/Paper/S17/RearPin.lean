module

public import Gacs.Paper.S17.LosingPin

/-! 16.4 → vertical clock. Account for the whole physical rear line, including stale Frozen pulses and initially arbitrary pending timers. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ}
namespace Stage
variable (j : Stage p d) {x : ℤ} {r : Bool} {n : ℕ} {a u b t : Time}

/-- No directed signal has zero height. -/
theorem no_short (r : Bool) (v : Pin) : ¬shortPin r 0 v := by
  rintro ⟨g,h⟩
  unfold Fourteen.height at h
  cases r <;> simp [points] at g <;> omega

/-- The time to clear all levels up to `n`: a full timer for each level up to `delta`,
then one call for each level past it. -/
def pinTime (a : Time) (n : ℕ) :=
  a+((min n delta:ℕ)*tau (coolTime+1) j.M.P.upper+(n-delta:ℕ)*tau 1 j.M.P.upper)

/-- Up to `delta` every level costs a full timer. -/
theorem pinTime_low (a : Time) (low : n ≤ delta) :
    j.pinTime a n = a+n*tau (coolTime+1) j.M.P.upper := by
  simp [pinTime,min_eq_left low,Nat.sub_eq_zero_of_le low]

/-- Unfold the last period exactly. -/
theorem next_pinTime (a : Time) (n : ℕ) :
    j.pinTime a (n+1) = j.pinTime a n + j.pinStep n := by
  unfold pinTime pinStep
  split
  · rename_i low
    rw [min_eq_left (Nat.succ_le_of_lt low),min_eq_left low.le,
      Nat.sub_eq_zero_of_le (Nat.succ_le_of_lt low),Nat.sub_eq_zero_of_le low.le]
    push_cast; ring
  · rename_i high
    have h := not_lt.mp high
    rw [min_eq_right (h.trans (Nat.le_succ n)),min_eq_right h,Nat.succ_sub h]
    push_cast; ring

/-- The last levels of a pin start long after support has been counted. -/
theorem pinTime_wide (a : Time) (wide : 62 ≤ n) : a+86*j.M.P.upper ≤ j.pinTime a n := by
  unfold pinTime
  gcongr
  have m : min n delta = 21 := min_eq_right (by change 21 ≤ n; omega)
  rw [m]
  refine le_trans ?_ le_self_add
  unfold tau
  rw [←mul_assoc]
  gcongr
  rw [show coolTime = 128 by rfl]
  norm_num

/-- Follow a directed stale pin back across real observed shoulder
pairs. No sign or age restriction is placed on the forward side. -/
theorem rear_empty (line : ℕ → ℤ)
    (aged : j.pinTime a n ≤ b)
    (life : ∀ i, i < n → MemberRun j.A (line i) a b)
    (step : ∀ i, i < n → Gap15.near j.A (line i) r = line (i+1))
    (links : ∀ i, i < n → ∀ u ∈ Set.Icc a b, Gap15.neighborsAt j.A (line i) r u) :
    ¬shortPin r n (j.A.F (j.h (line 0) b)).frozen := by
  induction n generalizing line b with
  | zero => exact no_short _ _
  | succ n ih =>
    rw [next_pinTime] at aged
    have start : a ≤ j.pinTime a n := le_self_add
    have time : j.pinTime a n ≤ b := le_self_add.trans aged
    apply j.fade ((life 0 (Nat.succ_pos _)).during start time le_rfl) aged
    · exact fun u l => links 0 (Nat.succ_pos _) u ⟨start.trans l.1,l.2⟩
    · intro u hu
      rw [step 0 (Nat.succ_pos _)]
      exact ih (fun i => line (i+1)) hu.1
        (fun i l => (life (i+1) (Nat.succ_lt_succ l)).during le_rfl (start.trans hu.1) hu.2)
        (fun i l => step (i+1) (Nat.succ_lt_succ l))
        (fun i l v hv => links (i+1) (Nat.succ_lt_succ l) v ⟨hv.1,hv.2.trans hu.2⟩)
    · intro u hu
      exact ih line hu.1
        (fun i l => (life i (Nat.lt_succ_of_lt l)).during le_rfl (start.trans hu.1) hu.2)
        (fun i l => step i (Nat.lt_succ_of_lt l))
        (fun i l v hv => links i (Nat.lt_succ_of_lt l) v ⟨hv.1,hv.2.trans hu.2⟩)
    by_cases low : n+1 < Twelve.reach
    · exact .inl low
    refine .inr fun u hu => ?_
    have wide : 62 ≤ n := by change ¬n+1 < 63 at low; omega
    let P (m : ℕ) (y : ℤ) := ∃ i, i+m ≤ 43 ∧ y = line i
    have back : j.Backed P r a b := by
      rintro m y ⟨i,hi,rfl⟩
      refine ⟨life i (by omega),fun v hv => .inr ⟨links i (by omega) v hv,?_,i+1,by omega,step i (by omega)⟩⟩
      rw [step i (by omega)]
      exact (life (i+1) (by omega)).live v hv
    refine back.enough ⟨0,by decide,rfl⟩ (le_trans ?_ hu.1) hu.2
    exact j.pinTime_wide a wide

/-- Testing both orientations through the full permitted height
certifies an actual thaw, regardless of the stale direction bit. -/
theorem thaw {v : Pin} (f : ¬shortPin r Twelve.reach v)
    (g : ¬shortPin (!r) Twelve.reach v) : v.val = 0 := by
  obtain ⟨l,h⟩ := Set.mem_Icc.mp v.property
  have bound : Fourteen.height v ≤ Twelve.reach := by unfold Fourteen.height; omega
  have m : ¬points v r := fun w => f ⟨w,bound⟩
  have n : ¬points v (!r) := fun w => g ⟨w,bound⟩
  cases r <;> simp [points] at m n <;> omega

end Stage
end
end Gacs.Paper.Frontier
