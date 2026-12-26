module

public import Bind22.EndTies

/-! The count of dates that leaves a long stretch without a loss. Every loss is near one of at most N marks. A loss that
comes long after the row had time to fill is worn, and there are at most K of these. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Front
open scoped Classical
noncomputable section

/-- What n open marks may cost: each at most the time to fill the row, and its own neighbourhood. -/
def price (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => price N n+(2600*(N-n)+55702)

theorem price_mono (N : ℕ) : Monotone (price N) := monotone_nat_of_le_succ fun n => by
  change price N n ≤ price N n+_
  omega

theorem price_step {N m n : ℕ} (lt : m < n) (top : n ≤ N) : price N m+(2600*(N-n+1)+55702) ≤ price N n := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  have := price_mono N (show m ≤ n by omega)
  change _ ≤ price N n+(2600*(N-n)+55702)
  omega

theorem quiet_stretch {ι : Type*} {h s₀ T : ℝ} (pos : 0 < h) {I : Finset ι} {D : ι → ℝ} {N K : ℕ} (size : I.card ≤ N)
    {Loss Worn : ℝ → Prop}
    (first : ∀ s, (∃ w, Loss w ∧ s < w ∧ w ≤ T) → ∃ w, Loss w ∧ s < w ∧ w ≤ T ∧ ∀ w', Loss w' → s < w' → w ≤ w')
    (near₀ : ∀ w, Loss w → s₀ < w → w ≤ T → ∃ i ∈ I, D i ≤ w+11300*h ∧ w ≤ D i+40400*h)
    (late : ∀ s w, s₀ ≤ s → Loss w → s < w → w ≤ T → (∀ w', Loss w' → s < w' → w ≤ w') →
      s+(2600*((N-(I.filter (s < D ·)).card+1 : ℕ):ℝ)+4001)*h ≤ w → Worn w)
    (few : ∀ S : Finset ℝ, (∀ o ∈ S, Worn o ∧ s₀ < o ∧ o ≤ T) → S.card ≤ K)
    (room : s₀+(price N N+(K+1)*276100)*h ≤ T) :
    ∃ x, s₀ ≤ x ∧ x+276100*h ≤ T ∧ ∀ w, Loss w → x < w → x+276100*h < w := by
  let O (s : ℝ) : Finset ι := I.filter fun i => s < D i+40400*h
  have Omono {s s' : ℝ} (le : s ≤ s') : O s' ⊆ O s := fun i hi => by
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨a,le.trans_lt b⟩
  have cap (s : ℝ) : (O s).card ≤ N := (Finset.card_le_card (Finset.filter_subset _ _)).trans size
  have main : ∀ n, ∀ s, ∀ S : Finset ℝ, (O s).card = n → s₀ ≤ s → (∀ o ∈ S, Worn o ∧ s₀ < o ∧ o ≤ T ∧ o ≤ s) →
      s+(price N n+(K-S.card+1)*276100)*h ≤ T →
      ∃ x, s₀ ≤ x ∧ x+276100*h ≤ T ∧ ∀ w, Loss w → x < w → x+276100*h < w := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro s S hn ss worn fits
    have used : (S.card:ℝ) ≤ K := by exact_mod_cast few S fun o ho => ⟨(worn o ho).1,(worn o ho).2.1,(worn o ho).2.2.1⟩
    have paid : (0:ℝ) ≤ price N n := Nat.cast_nonneg _
    have free : s+276100*h ≤ T := by
      refine le_trans ?_ fits
      gcongr
      nlinarith
    by_cases bad : ∃ w, Loss w ∧ s < w ∧ w ≤ s+276100*h
    swap
    · push Not at bad
      exact ⟨s,ss,free,bad⟩
    obtain ⟨w₁,l₁,sw₁,w₁s⟩ := bad
    obtain ⟨w,lw,sw,wT,least⟩ := first s ⟨w₁,l₁,sw₁,w₁s.trans free⟩
    have ws : w ≤ s+276100*h := (least w₁ l₁ sw₁).trans w₁s
    obtain ⟨i₀,hi₀,a₀,b₀⟩ := near₀ w lw (ss.trans_lt sw) wT
    have open₀ : i₀ ∈ O s := Finset.mem_filter.mpr ⟨hi₀,sw.trans_le b₀⟩
    obtain ⟨i,hi,low⟩ := Finset.exists_min_image (O s) D ⟨i₀,open₀⟩
    have iw : D i ≤ w+11300*h := (low i₀ open₀).trans a₀
    have after : s < D i+40400*h := (Finset.mem_filter.mp hi).2
    have top : n ≤ N := hn ▸ cap s
    -- closing the mark i
    have drop {s' : ℝ} (le : D i+40400*h ≤ s') : (O s').card < n := by
      rw [←hn]
      refine Finset.card_lt_card ⟨Omono (after.le.trans le),fun sub => ?_⟩
      exact absurd (Finset.mem_filter.mp (sub hi)).2 (not_lt.mpr le)
    have cost {m : ℕ} (lt : m < n) : (price N m:ℝ)+(2600*((N-n+1:ℕ):ℝ)+55702) ≤ price N n := by
      exact_mod_cast price_step lt top
    by_cases soon : D i ≤ s+(2600*((N-n+1:ℕ):ℝ)+15302)*h
    · have lt := drop le_rfl
      refine ih _ lt (D i+40400*h) S rfl (by linarith) (fun o ho => ?_) ?_
      · obtain ⟨p,q,r,t⟩ := worn o ho
        exact ⟨p,q,r,t.trans after.le⟩
      have := mul_le_mul_of_nonneg_right (cost lt) pos.le
      nlinarith
    push Not at soon
    have all : O s ⊆ I.filter (s < D ·) := fun k hk => by
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1,?_⟩
      have : (0:ℝ) ≤ (2600*((N-n+1:ℕ):ℝ)+15302)*h := by positivity
      linarith [low k hk]
    have old : Worn w := by
      refine late s w ss lw sw wT least ?_
      have le : N-(I.filter (s < D ·)).card+1 ≤ N-n+1 := by
        have := Finset.card_le_card all
        omega
      have : ((N-(I.filter (s < D ·)).card+1:ℕ):ℝ)*h ≤ ((N-n+1:ℕ):ℝ)*h := by
        gcongr
      nlinarith
    have new : w ∉ S := fun mem => absurd (worn w mem).2.2.2 (not_le.mpr sw)
    have lt := drop (le_max_left (D i+40400*h) w)
    have after' : s ≤ max (D i+40400*h) w := sw.le.trans (le_max_right _ _)
    refine ih _ lt (max (D i+40400*h) w) (insert w S) rfl (ss.trans after') (fun o ho => ?_) ?_
    · rcases Finset.mem_insert.mp ho with rfl|ho
      · exact ⟨old,ss.trans_lt sw,wT,le_max_right _ _⟩
      obtain ⟨p,q,r,t⟩ := worn o ho
      exact ⟨p,q,r,t.trans after'⟩
    rw [Finset.card_insert_of_notMem new]
    have most : max (D i+40400*h) w ≤ s+(276100+51700)*h := max_le (by linarith) (by nlinarith)
    have := mul_le_mul_of_nonneg_right (cost lt) pos.le
    have : (0:ℝ) ≤ ((N-n+1:ℕ):ℝ)*h := by positivity
    push_cast
    nlinarith
  refine main _ s₀ ∅ rfl le_rfl (by simp) (le_trans ?_ room)
  have := (Nat.cast_le (α:=ℝ)).mpr (price_mono N (cap s₀))
  simp only [Finset.card_empty,Nat.cast_zero,sub_zero]
  gcongr

/-- At most 2 worn losses in each stretch of 1,525,300 dwells makes at most 6 in three of them. -/
theorem six_worn {h s₀ T : ℝ} {Worn : ℝ → Prop} (short : T ≤ s₀+3*(1525300*h))
    (two : ∀ u, s₀ ≤ u → ∀ S : Finset ℝ, (∀ o ∈ S, Worn o ∧ u < o ∧ o ≤ u+1525300*h ∧ o ≤ T) → S.card ≤ 2)
    (pos : 0 < h) (S : Finset ℝ) (all : ∀ o ∈ S, Worn o ∧ s₀ < o ∧ o ≤ T) : S.card ≤ 6 := by
  let P (n : ℕ) : Finset ℝ := S.filter fun o => s₀+n*(1525300*h) < o ∧ o ≤ s₀+n*(1525300*h)+1525300*h
  have part (n : ℕ) : (P n).card ≤ 2 := two (s₀+n*(1525300*h)) (by have : (0:ℝ) ≤ n*(1525300*h) := by positivity
                                                                   linarith) (P n) fun o ho => by
    obtain ⟨mem,a,b⟩ := Finset.mem_filter.mp ho
    exact ⟨(all o mem).1,a,b,(all o mem).2.2⟩
  have cover : S ⊆ P 0 ∪ (P 1 ∪ P 2) := by
    intro o ho
    obtain ⟨-,a,b⟩ := all o ho
    simp only [P,Finset.mem_union,Finset.mem_filter,ho,true_and]
    push_cast
    by_cases x : o ≤ s₀+1525300*h
    · exact .inl ⟨by linarith,by linarith⟩
    by_cases y : o ≤ s₀+2*(1525300*h)
    · exact .inr (.inl ⟨by linarith,by linarith⟩)
    exact .inr (.inr ⟨by linarith,by linarith⟩)
  have := (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  have := part 0
  have := part 1
  have := part 2
  omega

theorem price_full : price 23 23 = 1998746 := by decide

/-- The account for 23 marks and 6 worn losses, from 82,000 to 4,588,000 dwells after the hit. -/
theorem end_fits {h v : ℝ} (pos : 0 < h) : v+82000*h+(price 23 23+((6:ℕ)+1)*276100)*h ≤ v+4588000*h := by
  rw [price_full]
  push_cast
  nlinarith
end
end Gacs.Paper.Frontier.Front
