module

public import Bind22.EndQuiet

/-! The same count with one price for every mark: the time to fill the widest row. It needs no account of which pitches are
empty at a date. With four standing layers outside the strike there is room for it. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Front
open scoped Classical
noncomputable section

/-- Every loss is near one of at most N marks, and a first loss later than F dwells after s is worn, at most K of these.
A worn loss closes its own mark, so it adds only
276,100-F to the price of the mark. -/
theorem quiet_flat {ι : Type*} {h s₀ T F : ℝ} (pos : 0 < h) (F0 : 0 ≤ F) (F1 : F ≤ 276100) {I : Finset ι} {D : ι → ℝ} {N K : ℕ}
    (size : I.card ≤ N) {Loss Worn : ℝ → Prop}
    (first : ∀ s, (∃ w, Loss w ∧ s < w ∧ w ≤ T) → ∃ w, Loss w ∧ s < w ∧ w ≤ T ∧ ∀ w', Loss w' → s < w' → w ≤ w')
    (near₀ : ∀ w, Loss w → s₀ < w → w ≤ T → ∃ i ∈ I, D i ≤ w+11300*h ∧ w ≤ D i+40400*h)
    (late : ∀ s w, s₀ ≤ s → Loss w → s < w → w ≤ T → (∀ w', Loss w' → s < w' → w ≤ w') → s+F*h < w → Worn w)
    (few : ∀ S : Finset ℝ, (∀ o ∈ S, Worn o ∧ s₀ < o ∧ o ≤ T) → S.card ≤ K)
    (room : s₀+(N*(F+51700)+K*(276100-F)+276100)*h ≤ T) :
    ∃ x, s₀ ≤ x ∧ x+276100*h ≤ T ∧ ∀ w, Loss w → x < w → x+276100*h < w := by
  let O (s : ℝ) : Finset ι := I.filter fun i => s < D i+40400*h
  have Omono {s s' : ℝ} (le : s ≤ s') : O s' ⊆ O s := fun i hi => by
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨a,le.trans_lt b⟩
  have main : ∀ n, ∀ s, ∀ S : Finset ℝ, (O s).card = n → s₀ ≤ s → (∀ o ∈ S, Worn o ∧ s₀ < o ∧ o ≤ T ∧ o ≤ s) →
      s+(n*(F+51700)+(K-S.card)*(276100-F)+276100)*h ≤ T →
      ∃ x, s₀ ≤ x ∧ x+276100*h ≤ T ∧ ∀ w, Loss w → x < w → x+276100*h < w := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro s S hn ss worn fits
    have used : (S.card:ℝ) ≤ K := by exact_mod_cast few S fun o ho => ⟨(worn o ho).1,(worn o ho).2.1,(worn o ho).2.2.1⟩
    have paid : (0:ℝ) ≤ n*(F+51700) := by positivity
    have free : s+276100*h ≤ T := by
      refine le_trans ?_ fits
      gcongr
      nlinarith [mul_nonneg (sub_nonneg.mpr used) (sub_nonneg.mpr F1)]
    by_cases bad : ∃ w, Loss w ∧ s < w ∧ w ≤ s+276100*h
    swap
    · push Not at bad
      exact ⟨s,ss,free,bad⟩
    obtain ⟨w₁,l₁,sw₁,w₁s⟩ := bad
    obtain ⟨w,lw,sw,wT,least⟩ := first s ⟨w₁,l₁,sw₁,w₁s.trans free⟩
    have ws : w ≤ s+276100*h := (least w₁ l₁ sw₁).trans w₁s
    obtain ⟨i,mem,iw,wi⟩ := near₀ w lw (ss.trans_lt sw) wT
    have hi : i ∈ O s := Finset.mem_filter.mpr ⟨mem,sw.trans_le wi⟩
    have drop {s' : ℝ} (ss' : s ≤ s') (le : D i+40400*h ≤ s') : (O s').card < n := by
      rw [←hn]
      refine Finset.card_lt_card ⟨Omono ss',fun sub => ?_⟩
      exact absurd (Finset.mem_filter.mp (sub hi)).2 (not_lt.mpr le)
    have cost {m : ℕ} (lt : m < n) : (m:ℝ)*(F+51700)*h+(F+51700)*h ≤ n*(F+51700)*h := by
      have : (m:ℝ)+1 ≤ n := by exact_mod_cast lt
      have q : (0:ℝ) ≤ (F+51700)*h := by positivity
      nlinarith [mul_le_mul_of_nonneg_right this q]
    have after : s ≤ D i+40400*h := sw.le.trans wi
    have lt := drop after le_rfl
    by_cases soon : w ≤ s+F*h
    · refine ih _ lt (D i+40400*h) S rfl (ss.trans after) (fun o ho => ?_) ?_
      · obtain ⟨p,q,r,t⟩ := worn o ho
        exact ⟨p,q,r,t.trans after⟩
      linarith [cost lt]
    have old : Worn w := late s w ss lw sw wT least (not_le.mp soon)
    have new : w ∉ S := fun mem => absurd (worn w mem).2.2.2 (not_le.mpr sw)
    refine ih _ lt (D i+40400*h) (insert w S) rfl (ss.trans after) (fun o ho => ?_) ?_
    · rcases Finset.mem_insert.mp ho with rfl|ho
      · exact ⟨old,ss.trans_lt sw,wT,wi⟩
      obtain ⟨p,q,r,t⟩ := worn o ho
      exact ⟨p,q,r,t.trans after⟩
    rw [Finset.card_insert_of_notMem new]
    have : (0:ℝ) ≤ F*h := by positivity
    push_cast
    linarith [cost lt]
  refine main _ s₀ ∅ rfl le_rfl (by simp) (le_trans ?_ room)
  have few' : ((O s₀).card:ℝ) ≤ N := by exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans size
  have g := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right few' (by linarith : (0:ℝ) ≤ F+51700)) pos.le
  simp only [Finset.card_empty,Nat.cast_zero,sub_zero]
  linarith

/-- The account for 32 marks, 10 worn losses and rows of at most 46 pitches, from 82,000 to 7,668,000 dwells: four standing
layers outside the strike, each good for 1,540,000 dwells. No constant of the machine changes. -/
theorem flat_fits {h v : ℝ} (pos : 0 < h) :
    v+82000*h+((32:ℕ)*((2600*46+4001)+51700)+(10:ℕ)*(276100-(2600*46+4001))+276100)*h ≤ v+7668000*h := by
  push_cast
  nlinarith
end
end Gacs.Paper.Frontier.Front
