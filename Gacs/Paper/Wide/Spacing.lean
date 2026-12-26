module

public import Gacs.Paper.Frontier.Column
public import Gacs.Paper.S17.Trials

/-! §17.2 → §19.7. Charge old damage through the full 22-attempt recovery interval before applying the vote separation lemma. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

namespace Stage
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {r t u v : Time}

/-- One quarter of a Compute repetition has room for 24,000 ages
even after allowing Q columns of skew at each end. -/
theorem guard_quarter (s : Level) : 24000 + 2*s.Q ≤ s.compute / 3 / 4 := by
  have q := (stages s).1
  have k := s.plan.positive
  have p : 9 ≤ s.next.P := s.plan.wide.trans (divides_colony s.plan (s.n+1)).1
  have r : 9^3*(9+1) ≤ s.plan.R :=
    (Nat.mul_le_mul (Nat.pow_le_pow_left s.plan.wide _) (Nat.add_le_add_right s.plan.wide _)).trans
      s.plan.ample
  have e := Nat.mul_le_mul_right s.Q (Nat.mul_le_mul (Nat.mul_le_mul k r) p)
  unfold Level.compute
  omega

/-- At least 24,000 ordinary ages on a continuously monitored thawed
column pay for the entire recovery reserve, including the direct damage
window. The starting time need not be a switch. -/
theorem price_gap (run : MemberRun j.A x u v)
    (free : ∀ t ∈ Set.Ico u v, (j.A.F (j.h x t)).frozen.val = 0)
    (elapsed : (j.A.F (j.h x u)).age.val + 24000 ≤ (j.A.F (j.h x v)).age.val) :
    u+2095715*j.s.high ≤ v := by
  let level := (j.A.F (j.h x u)).age.val + 24000
  let young := fun z => (j.A.F z).age.val < level
  have small : young (j.h x u) := by unfold young level; omega
  obtain ⟨t,l,h,sw,high,_⟩ := Seventeen.firstExit (x:=x) j.ground.regular.right
    j.ground.regular.finite run.first small (not_lt.mpr elapsed)
  obtain ⟨ps,q⟩ := to_switch (run.during le_rfl l.le h)
    (fun a w => free a ⟨w.1,w.2.trans_le h⟩) sw
  obtain ⟨cost,amount⟩ := Tick.total q
  have charge := partial_cost j.A j.c.wait q
  have length : 3143573 ≤ ps.length - (delta+1) := by
    change ((j.A.F (j.h x t)).age.val:ℤ)-(j.A.F (j.h x u)).age.val ≤ _ at amount
    change ¬ (j.A.F (j.h x t)).age.val < (j.A.F (j.h x u)).age.val+24000 at high
    norm_num [p₁,p₀] at charge
    unfold delta
    omega
  have time := Fifteen.full_time j.A
    ⟨Fifteen.weaken q (fun _ _ k => .inl (.inl k.upright)),(Tick.count q).1.trans (by omega)⟩
    (Fifteen.weaken q (fun _ _ k => k.dwell)) (Fifteen.weaken q (fun _ _ k => k.no_transfer))
  have rate : 2*j.s.high ≤ 3*j.s.low := (limits j.s).2.2.2.2
  have price : 2095715*j.s.high ≤ 3143573*j.s.low := by
    rw [←NNReal.coe_le_coe] at rate ⊢
    push_cast at rate ⊢
    have n : (0:ℝ) ≤ (j.s.low:ℝ) := j.s.low.2
    linarith only [rate,n]
  have enough : (3143573:Time) ≤ ↑(ps.length-(delta+1)) := by exact_mod_cast length
  exact le_trans (add_le_add_right (price.trans (mul_le_mul_of_nonneg_right enough zero_le)) u)
    (time.trans h)


/-- Include a whole recovery interval *before* every critical read.
An untouched shadow excludes an older burst still within its budget. -/
def shadow (s : Level) (f : Set Time) :=
  {t | ∃ u ∈ f, t ≤ u ∧ u ≤ t + 2095700*s.high}

/-- A physical interval witness for two calls in distinct repetitions.
No separation or recovery time is presumed. The leading quarter of
the later repetition is kept free of critical input and vote reads.
Spatial age skew is allowed to cost Q at each endpoint. -/
def alignedRounds (j : Stage p d) (f : Fin 3 → Set Time) :=
  ∀ i k, i < k → ∀ t ∈ f i, ∀ w ∈ f k, ∃ x : ℤ,
    MemberRun j.A x t w ∧
    (∀ z ∈ Set.Ico t w, (j.A.F (j.h x z)).frozen.val = 0) ∧
    (j.A.F (j.h x t)).age.val ≤ j.s.compute + (i.val+1)*(j.s.compute/3) + j.s.Q ∧
    j.s.compute + k.val*(j.s.compute/3) + j.s.compute/3/4 ≤
      (j.A.F (j.h x w)).age.val + j.s.Q

/-- Convert one pair of protected readings into separation of every
date in their two recovery shadows, in physical time. -/
theorem ordered_shadows {f : Fin 3 → Set Time} (ok : j.alignedRounds f)
    {i k : Fin 3} (lt : i < k) (a : u ∈ shadow j.s (f i)) (b : v ∈ shadow j.s (f k)) :
    (u:ℝ)+15*(j.s.high:ℝ) ≤ (v:ℝ) := by
  obtain ⟨t,h,ut,_⟩ := a
  obtain ⟨w,l,_,wv⟩ := b
  obtain ⟨x,run,clean,lower,higher⟩ := ok i k lt t h w l
  have space := guard_quarter j.s
  have order := Nat.mul_le_mul_right (j.s.compute/3) (show i.val+1 ≤ k.val from lt)
  have z := price_gap run clean (by omega)
  rw [←NNReal.coe_le_coe] at ut z wv
  push_cast at z wv
  linarith only [ut,z,wv]

/-- The original 15H island bound now applies to the complete
lookbacks of these three repetitions, not just the burst dates. -/
theorem guarded_rounds {f : Fin 3 → Set Time} (ok : j.alignedRounds f) :
    Twenty.separated j.s (fun i => shadow j.s (f i)) := by
  intro i k ne u a v b
  change ¬ |(u:ℝ)-v| < 15*(j.s.high:ℝ)
  rw [abs_lt]
  rcases lt_or_gt_of_ne ne with lt|lt
  · have z := ordered_shadows ok lt a b
    exact fun bad => by linarith only [z,bad.1]
  have z := ordered_shadows ok lt b a
  exact fun bad => by linarith only [z,bad.2]

/-- At least two repetitions have no direct hit in their entire
recovery lookback. Whether all of their required work was performed
and their inputs survived remains a separate question. -/
theorem protected_votes {f : Fin 3 → Set Time} (ok : j.alignedRounds f)
    (g : Twenty.guarded j.r j.h x t false) :
    three (fun i => shadow j.s (f i)) {w | smudge j.s j.L j.h x t w} :=
  good_two j.r j.h g (guarded_rounds ok)


end Stage
end
end Gacs.Paper.Frontier
