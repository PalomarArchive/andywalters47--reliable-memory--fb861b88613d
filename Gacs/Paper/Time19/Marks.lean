module

public import Gacs.Paper.Time19.VisibilityGoal

/-! §10.3 → §19.5. Retain arbitrary replacement histories and charge
the actual future inspection of each startup observer. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

variable (f : Layout) (n : ℕ)
theorem costs :
    Ten.radius (scales f.large) n ≤ 6 * (B f.R n:ℤ) ∧
    Ten.future (scales f.large) n ≤ 6 * (upper f.R n:ℝ) := by
  induction n with
  | zero => norm_num [Ten.radius,Ten.future,B,upper]
  | succ n ih =>
    have bs : 23 * B f.R n ≤ B f.R (n+1) := (Eleven.step f.large n).bigW
    have ht : 23 * (upper f.R n:ℝ) ≤ upper f.R (n+1) := (Eleven.step f.large n).bigH
    change Ten.radius (scales f.large) n + 5*(B f.R (n+1):ℤ) + 15*(B f.R n:ℤ) ≤ _ ∧
      Ten.future (scales f.large) n + 5*(upper f.R (n+1):ℝ) + 15*(upper f.R n:ℝ) ≤ _
    constructor
    · omega
    linarith [ih.2,Nat.cast_nonneg (α:=ℝ) (upper f.R n)]

variable {b : Bottom} (q : Scheme b) (w v : Sample b)
  {x y : ℤ} {t d : Time}

theorem recorded :
    Ten.damage (layer (scheme q) n).L.bad (hist (scheme q) n w) = scars b n w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have p := Nineteen.recorded q w n
    unfold propagate at p
    rw [p,ih]
    rfl

theorem atMark (n : ℕ) :
    marked (atLevel b n) (layer (scheme q) n) (hist (scheme q) n w) x t ↔
      Ten.point x t ∈ scars b (n+1) w := by
  unfold marked bigDamage
  rw [recorded]
  rfl

theorem seenScars (bound : t + 6*(upper b.plan.R n:Time) ≤ d)
    (eq : Lift21.agrees (band b.plan n x) d w v)
    (near : |y-x| ≤ (B b.plan.R n:ℤ)) :
    Ten.point y t ∈ scars b n w ↔ Ten.point y t ∈ scars b n v := by
  apply Ten.startup_view (scales b.plan.large) b.tr n w v y t
  intro i date z lo hi
  obtain ⟨space,time⟩ := costs b.plan n
  rw [abs_le] at near
  refine eq i ?_ z (Finset.mem_Icc.mpr (by constructor <;> omega))
  rw [Nat.le_floor_iff zero_le, ← NNReal.coe_le_coe]
  rw [← NNReal.coe_le_coe] at bound
  push_cast at bound ⊢
  linarith

theorem floorZero (bound : t ≤ d)
    (eq : Lift21.agrees (band b.plan 0 x) d w v) :
    Ten.mark b.tr w x t = Ten.mark b.tr v x t := by
  have n' := Nat.floor_mono bound
  have e (i : ℕ) (q : i ≤ ⌊d⌋₊) (z : ℤ) (l : x-1 ≤ z) (h : z ≤ x+1) :
      w i z = v i z := by
    apply eq i q
    rw [band,Finset.mem_Icc,B]
    constructor <;> omega
  unfold Ten.mark hold
  cases k : ⌊t⌋₊ with
  | zero => rw [Ten.rows,Ten.rows,e 0 (Nat.zero_le _) x (by omega) (by omega)]
  | succ j =>
    rw [k] at n'
    have d' := (Nat.le_succ j).trans n'
    simp only [Ten.rows,Strong.localRow,Strong.line,e _ n' x (by omega) (by omega),
      e j d' (x-1) le_rfl (by omega), e j d' x (by omega) (by omega),
      e j d' (x+1) (by omega) le_rfl]
    congr 1

end
end Gacs.Paper.Frontier.Time19
