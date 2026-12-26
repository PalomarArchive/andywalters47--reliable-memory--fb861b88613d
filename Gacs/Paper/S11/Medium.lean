module

public import Gacs.Paper.S11.Latent

/-! Separating the two applications after Lemma 11.7.
P.112's all-letter stability claim conflicts with a first
switch. The homogeneous application instead needs the
robust tests at each level, starting with latent cells.
The lemma below isolates the remaining upper computations. -/

@[expose] public section

namespace Gacs.Paper.Eleven

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

open Ten (Rob Base Alphabet)
open Strong (Word Table Near)
open Seven (MarkedRule timeMark Paths fair)

variable {q : ℕ} {Tr : MarkedRule q}

/-- At time one the augmented state changes on every
path. Either the deterministic field is correct, in which
case it changes, or the extra bit switches on. -/
theorem first_switch (m : timeMark Tr) (w : Paths (q+1)) (x : ℤ) :
    Ten.mark Tr w x 1 ≠ Ten.mark Tr w x 0 := by
  simp only [Ten.mark,hold,Nat.floor_one,Nat.floor_zero]
  intro h
  have a : Seven.Det (w 1 x) = Tr (Strong.localRow Strong.line w 0 x) := by
    by_contra d
    have k := (Ten.row_bad Tr w 0 x).mpr d
    rw [h] at k
    exact Bool.false_ne_true k
  exact Seven.marked_change m a (congrArg Prod.fst h)

/-- For either stated radius D₁≥1 the probability of
a change before 2D₁ is one, contradicting any demand in
5.11 for that probability to be small on the full state. -/
theorem first_unstable (m : timeMark Tr) (μ : Measure (Paths (q+1))) [IsProbabilityMeasure μ]
    {D : Time} (radius : 1 ≤ D) (x : ℤ) :
    μ.real (changes (Ten.mark Tr) x (2*D)) = 1 := by
  have all : changes (Ten.mark Tr) x (2*D) = Set.univ :=
    Set.eq_univ_of_forall fun w => ⟨1,by
      rw [two_mul]
      exact radius.trans_lt (lt_add_of_pos_right _ (lt_of_lt_of_le zero_lt_one radius)),
      first_switch m w x⟩
  rw [all,probReal_univ]

variable (f : Layout) {η : ℝ} (e : 0 < η) (s : η ≤ threshold f.R) (n : ℕ)
  {S D : Type} {L : Alphabet S D} {T : Ten.Input S → D} (rule : Ten.Rules L T)

def scheduledRob : Rob S D where
  L := L
  Tr := T
  B := B f.R n
  P := period f.large n
  ε := error f.R η n
  ε' := bias f.R η n
  width := (scales_pos f.large n).1
  noise := ⟨(positive f.large e n).1.le,price_small f.large e s n⟩
  bias := by
    obtain ⟨z,h⟩ := bias_tiny f.large e s n
    have u : (23:ℝ) ≤ f.R := by exact_mod_cast f.large
    exact ⟨z,h.le.trans ((div_le_iff₀ (by positivity)).mpr (by nlinarith))⟩
  rules := rule

/-- At the bottom a scheduled robust specification
with the declared latent letters coincides with the
previously verified discrete case. -/
theorem scheduled_first (sleep : Set (Word (q+1))) (fit : Word (q+1) → Word (q+1) → Prop) (m : timeMark Tr) :
    scheduledRob f e s 0 (sleep_rules sleep fit m) = firstRobust sleep fit m f e s := rfl

variable {A : Seven.Wide.Noise (q+1)} {H : Paths (q+1) → History ℤ S}

/-- Given the damage map in part (b) and a measurable
projected history, the computation certificates alone
suffice for the complete family of robust tests at this
level. The actual table pays for the restoration part. -/
theorem joint_paid (h : Seven.Nearby Tr A η)
    (map : Ten.damage L.bad ∘ H = Ten.islands (scales f.large) Tr n)
    (obs : Ten.Observable (scheduledRob f e s n rule) H)
    (comp : ∀ i x a,
      Seven.covers A (Seven.region ((scheduledRob f e s n rule).support (.comp i x a)))
        ((scheduledRob f e s n rule).event H (.comp i x a)) (Ten.bound (bias f.R η n) i)) :
    Seven.paid A ((scheduledRob f e s n rule).tests H obs) := by
  apply Ten.joint _ _ comp
  change Ten.restores A ((scales f.large).size n) (Ten.damage L.bad ∘ H)
    (ENNReal.ofReal (error f.R η n))
  rw [map]
  exact Ten.islands_paid _ Tr (prices f.large e s) h e.le n

end
end Gacs.Paper.Eleven
