module

public import Bind22.EndFlat

/-! The count for a long window. A pitch that is empty has used up its own mark, so with n marks open at most G-n pitches
are empty, and never more than the width W. All marks have the same neighbourhood; a one-time event with a wider one
counts as two. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Front
open scoped Classical
noncomputable section

/-- The time to fill the row while n marks are open. -/
def fill (W G n : ℕ) : ℕ := 2600*(min W (G-n)+1)+4001

/-- What n open marks may cost. -/
def costs (W G : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => costs W G n+(fill W G (n+1)+34200)

theorem cost_step {W G m n : ℕ} (lt : m < n) : costs W G m+(fill W G n+34200) ≤ costs W G n := by
  have mono : Monotone (costs W G) := monotone_nat_of_le_succ fun n => Nat.le_add_right _ _
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  exact Nat.add_le_add_right (mono (by omega)) _

theorem fill_anti {W G m n : ℕ} (le : m ≤ n) : fill W G n ≤ fill W G m := by
  unfold fill
  omega

/-- Every loss is near one of at most N marks. A first loss that comes later than the time to fill the row is worn, at most
K of these. A worn loss closes its own mark, so it adds only 276,100-B to the price, B the least time to fill. -/
theorem quiet_long {ι : Type*} {h s₀ T : ℝ} (pos : 0 < h) {I : Finset ι} {D : ι → ℝ} {W G N K B : ℕ}
    (size : I.card ≤ N) (least : B ≤ fill W G N) (B1 : B ≤ 276100) {Loss Worn : ℝ → Prop}
    (first : ∀ s, (∃ w, Loss w ∧ s < w ∧ w ≤ T) → ∃ w, Loss w ∧ s < w ∧ w ≤ T ∧ ∀ w', Loss w' → s < w' → w ≤ w')
    (near₀ : ∀ w, Loss w → s₀ < w → w ≤ T → ∃ i ∈ I, D i ≤ w+11300*h ∧ w ≤ D i+22900*h)
    (late : ∀ s w, s₀ ≤ s → Loss w → s < w → w ≤ T → (∀ w', Loss w' → s < w' → w ≤ w') →
      s+(fill W G (I.filter (s < D ·)).card:ℝ)*h < w → Worn w)
    (few : ∀ S : Finset ℝ, (∀ o ∈ S, Worn o ∧ s₀ < o ∧ o ≤ T) → S.card ≤ K)
    (room : s₀+(costs W G N+K*(276100-B)+276100)*h ≤ T) :
    ∃ x, s₀ ≤ x ∧ x+276100*h ≤ T ∧ ∀ w, Loss w → x < w → x+276100*h < w := by
  have B1' : (B:ℝ) ≤ 276100 := by exact_mod_cast B1
  let O (s : ℝ) : Finset ι := I.filter fun i => s < D i+22900*h
  have Omono {s s' : ℝ} (le : s ≤ s') : O s' ⊆ O s := fun i hi => by
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨a,le.trans_lt b⟩
  have cap (s : ℝ) : (O s).card ≤ N := (Finset.card_le_card (Finset.filter_subset _ _)).trans size
  have main : ∀ n, ∀ s, ∀ S : Finset ℝ, (O s).card = n → s₀ ≤ s → (∀ o ∈ S, Worn o ∧ s₀ < o ∧ o ≤ T ∧ o ≤ s) →
      s+(costs W G n+(K-S.card)*(276100-B)+276100)*h ≤ T →
      ∃ x, s₀ ≤ x ∧ x+276100*h ≤ T ∧ ∀ w, Loss w → x < w → x+276100*h < w := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro s S hn ss worn fits
    have used : (S.card:ℝ) ≤ K := by exact_mod_cast few S fun o ho => ⟨(worn o ho).1,(worn o ho).2.1,(worn o ho).2.2.1⟩
    have paid : (0:ℝ) ≤ costs W G n := Nat.cast_nonneg _
    have free : s+276100*h ≤ T := by
      refine le_trans ?_ fits
      gcongr
      nlinarith [mul_nonneg (sub_nonneg.mpr used) (sub_nonneg.mpr B1')]
    by_cases bad : ∃ w, Loss w ∧ s < w ∧ w ≤ s+276100*h
    swap
    · push Not at bad
      exact ⟨s,ss,free,bad⟩
    obtain ⟨w₁,l₁,sw₁,w₁s⟩ := bad
    obtain ⟨w,lw,sw,wT,min₀⟩ := first s ⟨w₁,l₁,sw₁,w₁s.trans free⟩
    have ws : w ≤ s+276100*h := (min₀ w₁ l₁ sw₁).trans w₁s
    obtain ⟨i₀,hi₀,a₀,b₀⟩ := near₀ w lw (ss.trans_lt sw) wT
    have open₀ : i₀ ∈ O s := Finset.mem_filter.mpr ⟨hi₀,sw.trans_le b₀⟩
    -- the earliest open mark
    obtain ⟨i,hi,low⟩ := Finset.exists_min_image (O s) D ⟨i₀,open₀⟩
    have iw : D i ≤ w+11300*h := (low i₀ open₀).trans a₀
    have after : s < D i+22900*h := (Finset.mem_filter.mp hi).2
    have top : n ≤ N := hn ▸ cap s
    have lt : (O (max (D i+22900*h) s)).card < n := by
      rw [←hn]
      refine Finset.card_lt_card ⟨Omono (le_max_right _ _),fun sub => ?_⟩
      exact absurd (Finset.mem_filter.mp (sub hi)).2 (not_lt.mpr (le_max_left _ _))
    rw [max_eq_left after.le] at lt
    have cost : (costs W G (O (D i+22900*h)).card:ℝ)*h+(fill W G n+34200)*h ≤ costs W G n*h := by
      rw [←add_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast cost_step (W:=W) (G:=G) lt) pos.le
    have base : (B:ℝ) ≤ fill W G n := by exact_mod_cast least.trans (fill_anti top)
    have base' : (B:ℝ)*h ≤ fill W G n*h := mul_le_mul_of_nonneg_right base pos.le
    have fpos : (0:ℝ) ≤ fill W G n*h := by positivity
    by_cases soon : D i ≤ s+(fill W G n+11300)*h
    · refine ih _ lt (D i+22900*h) S rfl (ss.trans after.le) (fun o ho => ?_) ?_
      · obtain ⟨p,q,r,t⟩ := worn o ho
        exact ⟨p,q,r,t.trans after.le⟩
      linarith
    push Not at soon
    have all : O s ⊆ I.filter (s < D ·) := fun k hk => by
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1,?_⟩
      linarith [low k hk]
    have old : Worn w := by
      refine late s w ss lw sw wT min₀ ?_
      have : (fill W G (I.filter (s < D ·)).card:ℝ) ≤ fill W G n := by
        exact_mod_cast fill_anti (hn ▸ Finset.card_le_card all)
      have := mul_le_mul_of_nonneg_right this pos.le
      linarith
    have new : w ∉ S := fun mem => absurd (worn w mem).2.2.2 (not_le.mpr sw)
    -- a worn loss: both the mark and one of the K are used up
    by_cases order : w ≤ D i+22900*h
    · refine ih _ lt (D i+22900*h) (insert w S) rfl (ss.trans after.le) (fun o ho => ?_) ?_
      · rcases Finset.mem_insert.mp ho with rfl|ho
        · exact ⟨old,ss.trans_lt sw,wT,order⟩
        obtain ⟨p,q,r,t⟩ := worn o ho
        exact ⟨p,q,r,t.trans after.le⟩
      rw [Finset.card_insert_of_notMem new]
      push_cast
      linarith
    push Not at order
    have lt' : (O w).card < n := (Finset.card_le_card (Omono order.le)).trans_lt lt
    refine ih _ lt' w (insert w S) rfl (ss.trans sw.le) (fun o ho => ?_) ?_
    · rcases Finset.mem_insert.mp ho with rfl|ho
      · exact ⟨old,ss.trans_lt sw,wT,le_rfl⟩
      obtain ⟨p,q,r,t⟩ := worn o ho
      exact ⟨p,q,r,t.trans sw.le⟩
    have cost' : (costs W G (O w).card:ℝ)*h+(fill W G n+34200)*h ≤ costs W G n*h := by
      rw [←add_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast cost_step (W:=W) (G:=G) lt') pos.le
    rw [Finset.card_insert_of_notMem new]
    push_cast
    linarith
  refine main _ s₀ ∅ rfl le_rfl (by simp) (le_trans ?_ room)
  have mono : Monotone (costs W G) := monotone_nat_of_le_succ fun n => Nat.le_add_right _ _
  have := mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℝ)).mpr (mono (cap s₀))) pos.le
  simp only [Finset.card_empty,Nat.cast_zero,sub_zero]
  linarith

/-- The account near an end, from 82,000 to 6,128,000 dwells. Marks: 18 struck pitches, 3 layers, 2 for the one-time event at
the wall, 2 stub pitches and 4 refills older than their timer. Width 43, at most 8 worn losses. -/
theorem long_fits {h v : ℝ} (pos : 0 < h) :
    v+82000*h+(costs 43 49 29+(8:ℕ)*(276100-(58601:ℕ))+276100)*h ≤ v+6128000*h := by
  have t : costs 43 49 29 = 3707829 := by decide
  rw [t]
  push_cast
  nlinarith
theorem long_least : 58601 ≤ fill 43 49 29 := by decide
end
end Gacs.Paper.Frontier.Front
