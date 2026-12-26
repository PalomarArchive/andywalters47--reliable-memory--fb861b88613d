module

public import Race.Ascent

/-! A home can be followed up to any later date: from the first fact of the climb alone. -/

@[expose] public section

namespace Gacs.Paper.Race.Ascent
variable {h : World} {K : ℕ} {A L D E T : ℝ} {reach : ℕ → ℝ} {z₀ t₀ : ℝ}

/-- The dates of rounds of length A at scale 0, and nothing else. -/
def beats (A t₀ : ℝ) (n i a : ℕ) : ℝ := t₀+A*(if i = 0 then a else n)

/-- Following without rounds which are paid for. -/
theorem hold (A0 : 0 < A) (D0 : 0 ≤ D) (slow : D ≤ E*(L-A)) (room : A < L) (steep : 4*D ≤ E)
    (keep : ∀ k ≤ K, ∀ z t t', h.home k z t → |z-z₀| ≤ E*((t-t₀)+2^k)+D*2^k → t₀ ≤ t → t ≤ t' →
      t' ≤ t+L*2^k → t' ≤ T →
        (∃ k' y, k ≤ k' ∧ k' ≤ K ∧ h.home k' y t' ∧ |y-z| ≤ D*2^k') ∨ h.tall K D reach z t t')
    {i : ℕ} (seed : h.home i z₀ t₀) (low : i ≤ K) {t : ℝ} (t0 : t₀ ≤ t) (tT : t ≤ T) :
    (∃ k y, k ≤ K ∧ h.home k y t ∧ |y-z₀| ≤ E*((t-t₀)+2^K)+2*D*2^K) ∨ Done h K D E reach z₀ t₀ t := by
  obtain ⟨n,n1,n2⟩ : ∃ n : ℕ, t₀+A*n ≤ t ∧ t < t₀+A*(n+1) := by
    refine ⟨⌊(t-t₀)/A⌋₊,?_,?_⟩
    · have := Nat.floor_le (show 0 ≤ (t-t₀)/A from div_nonneg (by linarith) A0.le)
      rw [le_div_iff₀ A0] at this
      linarith
    · have := Nat.lt_floor_add_one ((t-t₀)/A)
      rw [div_lt_iff₀ A0] at this
      linarith
  have f : Facts h K A L D E T reach z₀ t₀ (beats A t₀ n) (fun i => if i = 0 then n else 0) (fun _ _ => False) := by
    refine ⟨A0,D0,slow,room,steep,by simp [beats],fun i a l => ?_,fun i => ?_,fun i _ a l => ?_,keep,fun _ _ _ _ g => g.elim⟩
    · split at l
      · next e => subst e; simp only [beats,ite_true]; push_cast; ring
      · exact absurd l (Nat.not_lt_zero _)
    · rcases Nat.eq_zero_or_pos i with rfl|p
      · simp [beats]
      · simp [beats,p.ne']
    · refine le_trans ?_ (n1.trans tT)
      unfold beats
      split
      · next e =>
        rw [ite_eq_left e] at l
        have := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ).mpr l) A0.le
        linarith
      · exact le_rfl
  have e := E0 f
  have go : ∀ a ≤ n, Track h K L E z₀ t₀ 0 (t₀+A*a) ∨ Done h K D E reach z₀ t₀ (t₀+A*a) := by
    intro a
    induction a with
    | zero =>
      intro _
      refine .inl ⟨i,z₀,t₀,seed,Nat.zero_le _,low,le_rfl,by simp,?_,?_⟩
      · have : (0:ℝ) < 2^i := by positivity
        push_cast; linarith [mul_pos (A0.trans room) this]
      · rw [sub_self,abs_zero,sub_self]; positivity
    | succ a ih =>
      intro le
      have b (c : ℕ) : beats A t₀ n 0 c = t₀+A*c := by simp [beats]
      rcases ih (by omega) with tr|d
      · have := f.step (i:=0) (a:=a) (Nat.zero_le _) (by simpa using le) le_rfl (by rw [b]; exact tr)
        rw [b] at this
        exact this.imp And.left id
      · refine .inr (d.later ?_)
        push_cast; linarith
  rcases go n le_rfl with ⟨k,z,s,hh,_,kK,s0,st,late,near⟩|d
  swap
  · exact .inr (d.later n1)
  have pk : (0:ℝ) < 2^k := by positivity
  have kk := mono k K kK
  have near' : |z-z₀| ≤ E*((s-t₀)+2^k)+D*2^k := by linarith [mul_nonneg D0 pk.le]
  rcases f.keep k kK z s _ hh near' s0 st late (n1.trans tT) with ⟨k₁,y₁,a1,a2,a3,a4⟩|big
  swap
  · exact .inr ((f.toDone kK s0 le_rfl near' big).later n1)
  have p1 : (1:ℝ) ≤ 2^k₁ := one_le_pow₀ (by norm_num)
  have k1 := mono k₁ K a2
  have tri := abs_sub_le y₁ z z₀
  have m1 := mul_le_mul_of_nonneg_left (mono k k₁ a1) e
  have m2 := mul_le_mul_of_nonneg_left (show s-t₀ ≤ t₀+A*n-t₀ by linarith) e
  have near₁ : |y₁-z₀| ≤ E*((t₀+A*n-t₀)+2^k₁)+D*2^k₁ := by linarith
  have long : t ≤ t₀+A*n+L*2^k₁ := by
    have := mul_le_mul_of_nonneg_left p1 (A0.trans room).le
    linarith
  have start : t₀ ≤ t₀+A*n := by have : 0 ≤ A*n := by positivity
                                 linarith
  rcases f.keep k₁ a2 y₁ _ t a3 near₁ start n1 long tT with ⟨k₂,y₂,b1,b2,b3,b4⟩|big
  swap
  · exact .inr (f.toDone a2 start le_rfl near₁ big)
  refine .inl ⟨k₂,y₂,b2,b3,?_⟩
  have tri := abs_sub_le y₂ y₁ z₀
  have c1 := mul_le_mul_of_nonneg_left (mono k₂ K b2) D0
  have c2 := mul_le_mul_of_nonneg_left k1 D0
  have c3 := mul_le_mul_of_nonneg_left k1 e
  have c4 := mul_le_mul_of_nonneg_left (show t₀+A*n-t₀ ≤ t-t₀ by linarith) e
  linarith
end Gacs.Paper.Race.Ascent
#print axioms Gacs.Paper.Race.Ascent.hold
