module

public import Race.Group

/-! The climb of one block, without hardware. `home k z t` says that at date t an uncut home with exactly
k digits stands at z. `big k z t` is the same for a home which may
already have been cut; the finish starts from such a one. Two facts are used. `keep`: such a home can be followed for `L*2^k`, at the cost of
a move of `D*2^(new digits)`. `attempt`: a round at scale i which is not spoiled turns the home the round
has chosen into one with more digits. Then, if every scale up to K has one unspoiled round, a home with
more than K digits comes near before the end, and it is near: the move is at most `E*(time + scale)`.
The choice of the round need not be the home which is followed; any home of this scale near enough does. -/

@[expose] public section

namespace Gacs.Paper.Race.Ascent

structure World where
  home : ℕ → ℝ → ℝ → Prop
  big : ℕ → ℝ → ℝ → Prop

variable (h : World)

/-- A home with more than K digits near z, at some date from t to t'. -/
def World.tall (K : ℕ) (D : ℝ) (reach : ℕ → ℝ) (z t t' : ℝ) : Prop :=
  ∃ k y s, h.big k y s ∧ K < k ∧ t ≤ s ∧ s ≤ t' ∧ |y-z| ≤ D*2^K+reach k

structure Facts (K : ℕ) (A L D E T : ℝ) (reach : ℕ → ℝ) (z₀ t₀ : ℝ) (σ : ℕ → ℕ → ℝ) (N : ℕ → ℕ)
    (good : ℕ → ℕ → Prop) : Prop where
  A0 : 0 < A
  D0 : 0 ≤ D
  slow : D ≤ E*(L-A)
  room : A < L
  steep : 4*D ≤ E
  start : t₀ ≤ σ 0 0
  round : ∀ i a, a < N i → σ i (a+1) = σ i a+A*2^i
  phase : ∀ i, σ (i+1) 0 = σ i (N i)
  fits : ∀ i ≤ K, ∀ a ≤ N i, σ i a ≤ T
  keep : ∀ k ≤ K, ∀ z t t', h.home k z t → |z-z₀| ≤ E*((t-t₀)+2^k)+D*2^k → t₀ ≤ t → t ≤ t' →
    t' ≤ t+L*2^k → t' ≤ T →
      (∃ k' y, k ≤ k' ∧ k' ≤ K ∧ h.home k' y t' ∧ |y-z| ≤ D*2^k') ∨ h.tall K D reach z t t'
  attempt : ∀ i ≤ K, ∀ a < N i, good i a → (∃ z, h.home i z (σ i a) ∧ |z-z₀| ≤ E*((σ i a-t₀)+2^i)+D*2^i) →
    ∃ z, h.home i z (σ i a) ∧ |z-z₀| ≤ E*((σ i a-t₀)+2^i)+D*2^i ∧
      ((∃ k' y, i < k' ∧ k' ≤ K ∧ h.home k' y (σ i (a+1)) ∧ |y-z| ≤ D*2^k') ∨
        h.tall K D reach z (σ i a) (σ i (a+1)))

variable {h} {K : ℕ} {A L D E T : ℝ} {reach : ℕ → ℝ} {z₀ t₀ : ℝ} {σ : ℕ → ℕ → ℝ} {N : ℕ → ℕ}
    {good : ℕ → ℕ → Prop}

/-- A home with more than K digits has come near by date t. -/
def Done (h : World) (K : ℕ) (D E : ℝ) (reach : ℕ → ℝ) (z₀ t₀ t : ℝ) : Prop :=
  ∃ k y s, h.big k y s ∧ K < k ∧ t₀ ≤ s ∧ s ≤ t ∧ |y-z₀| ≤ E*((s-t₀)+2^K)+2*D*2^K+reach k

/-- The home on record: seen at s, not longer ago than it can be followed. -/
def Track (h : World) (K : ℕ) (L E : ℝ) (z₀ t₀ : ℝ) (i : ℕ) (t : ℝ) : Prop :=
  ∃ k z s, h.home k z s ∧ i ≤ k ∧ k ≤ K ∧ t₀ ≤ s ∧ s ≤ t ∧ t ≤ s+L*2^k ∧ |z-z₀| ≤ E*((s-t₀)+2^k)

theorem two (i k : ℕ) (lt : i < k) : 2*(2:ℝ)^i ≤ 2^k := by
  calc 2*(2:ℝ)^i = 2^(i+1) := by ring
    _ ≤ 2^k := pow_le_pow_right₀ (by norm_num) lt

theorem mono (i k : ℕ) (le : i ≤ k) : (2:ℝ)^i ≤ 2^k := pow_le_pow_right₀ (by norm_num) le

variable (f : Facts h K A L D E T reach z₀ t₀ σ N good)
include f

theorem E0 : 0 ≤ E := by linarith [f.D0,f.steep]

theorem Facts.toDone {z s t t' : ℝ} {k : ℕ} (kK : k ≤ K) (s0 : t₀ ≤ s) (st : s ≤ t)
    (near : |z-z₀| ≤ E*((s-t₀)+2^k)+D*2^k) (b : h.tall K D reach z t t') :
    Done h K D E reach z₀ t₀ t' := by
  obtain ⟨k',y,r,hh,big,r1,r2,d⟩ := b
  refine ⟨k',y,r,hh,big,by linarith,r2,?_⟩
  have tri := abs_sub_le y z z₀
  have e := E0 f
  have a := mul_le_mul_of_nonneg_left (mono k K kK) e
  have b := mul_le_mul_of_nonneg_left (mono k K kK) f.D0
  have c := mul_le_mul_of_nonneg_left (show s-t₀ ≤ r-t₀ by linarith) e
  linarith

/-- One round: either the record goes on, or it is renewed, or it rises. -/
theorem Facts.step {i a : ℕ} (iK : i ≤ K) (aN : a < N i) {l : ℕ} (il : i ≤ l)
    (tr : Track h K L E z₀ t₀ l (σ i a)) :
    ((Track h K L E z₀ t₀ l (σ i (a+1))) ∧ (good i a → Track h K L E z₀ t₀ (i+1) (σ i (a+1)))) ∨
      Done h K D E reach z₀ t₀ (σ i (a+1)) := by
  obtain ⟨k,z,s,hh,lk,kK,s0,st,late,near⟩ := tr
  have e := E0 f
  have d0 := f.D0
  have p : (0:ℝ) < 2^i := by positivity
  have pk : (0:ℝ) < 2^k := by positivity
  have next := f.round i a aN
  have inT := f.fits i iK (a+1) aN
  have ap := mul_pos f.A0 p
  have near' : |z-z₀| ≤ E*((s-t₀)+2^k)+D*2^k := by linarith [mul_nonneg d0 pk.le]
  rcases f.keep k kK z s (σ i a) hh near' s0 st late (by linarith) with ⟨k',y,kk,k'K,now,mv⟩|big
  swap
  · obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8⟩ := f.toDone kK s0 le_rfl near' big
    exact Or.inr ⟨a1,a2,a3,a4,a5,a6,by linarith,a8⟩
  -- the home seen now
  have pk' : (0:ℝ) < 2^k' := by positivity
  have tri := abs_sub_le y z z₀
  have ik' : (2:ℝ)^i ≤ 2^k' := mono _ _ (il.trans (lk.trans kk))
  have shortNow : σ i (a+1) ≤ σ i a+L*2^k' := by
    rw [next]
    have := mul_le_mul f.room.le ik' p.le (by linarith [f.A0,f.room])
    linarith
  have nowNear : |y-z₀| ≤ E*((σ i a-t₀)+2^k')+D*2^k' := by
    have a1 := mul_le_mul_of_nonneg_left (mono k k' kk) e
    have a2 := mul_le_mul_of_nonneg_left (show s-t₀ ≤ σ i a-t₀ by linarith) e
    linarith
  have stay : ∀ l' ≤ k, Track h K L E z₀ t₀ l' (σ i (a+1)) := by
    intro l' lk'
    by_cases old : σ i (a+1) ≤ s+L*2^k
    · exact ⟨k,z,s,hh,lk',kK,s0,by linarith,old,near⟩
    refine ⟨k',y,σ i a,now,lk'.trans kk,k'K,by linarith,by linarith,shortNow,?_⟩
    have long : (L-A)*2^k ≤ σ i a-s := by
      have := mul_le_mul_of_nonneg_left (mono i k (il.trans lk)) f.A0.le
      push Not at old
      linarith
    rcases Nat.eq_or_lt_of_le kk with same|up
    · subst same
      have a1 := mul_le_mul_of_nonneg_left long e
      have a2 := mul_le_mul_of_nonneg_right f.slow pk.le
      linarith
    · have a1 := mul_le_mul_of_nonneg_left (two k k' up) e
      have a2 := mul_le_mul_of_nonneg_left (show s-t₀ ≤ σ i a-t₀ by linarith) e
      have a3 := mul_le_mul_of_nonneg_right f.steep pk'.le
      linarith [mul_nonneg d0 pk'.le]
  by_cases g : good i a
  swap
  · exact Or.inl ⟨stay l lk,fun h => absurd h g⟩
  rcases Nat.eq_or_lt_of_le (il.trans (lk.trans kk)) with same|up
  · subst same
    obtain ⟨z',h',n',out⟩ := f.attempt i iK a aN g ⟨y,now,nowNear⟩
    rcases out with ⟨k'',y',up,cap,hh',mv'⟩|big
    · refine Or.inl ⟨stay l lk,fun _ => ⟨k'',y',σ i (a+1),hh',up,cap,by linarith,le_rfl,?_,?_⟩⟩
      · have : (0:ℝ) < 2^k'' := by positivity
        linarith [mul_pos (f.A0.trans f.room) this]
      · have pk'' : (0:ℝ) < 2^k'' := by positivity
        have t3 := abs_sub_le y' z' z₀
        have a1 := mul_le_mul_of_nonneg_left (two i k'' up) e
        have a2 := mul_le_mul_of_nonneg_left (two i k'' up) d0
        have a3 := mul_le_mul_of_nonneg_right f.steep pk''.le
        have a4 := mul_le_mul_of_nonneg_left (show σ i a-t₀ ≤ σ i (a+1)-t₀ by linarith) e
        linarith [mul_nonneg d0 pk''.le]
    · exact Or.inr (f.toDone iK (by linarith) le_rfl n' big)
  · rcases Nat.eq_or_lt_of_le kk with same|up'
    · subst same
      exact Or.inl ⟨stay l lk,fun _ => stay (i+1) up⟩
    refine Or.inl ⟨stay l lk,fun _ => ⟨k',y,σ i a,now,up,k'K,by linarith,by linarith,shortNow,?_⟩⟩
    have a1 := mul_le_mul_of_nonneg_left (two k k' up') e
    have a2 := mul_le_mul_of_nonneg_left (show s-t₀ ≤ σ i a-t₀ by linarith) e
    have a3 := mul_le_mul_of_nonneg_right f.steep pk'.le
    linarith [mul_nonneg d0 pk'.le]

omit f in
theorem Done.later {t t' : ℝ} (d : Done h K D E reach z₀ t₀ t) (le : t ≤ t') :
    Done h K D E reach z₀ t₀ t' := by
  obtain ⟨k,y,s,a,b,c,e,g⟩ := d
  exact ⟨k,y,s,a,b,c,e.trans le,g⟩

omit f in
theorem Track.lower {l l' : ℕ} {t : ℝ} (d : Track h K L E z₀ t₀ l t) (le : l' ≤ l) :
    Track h K L E z₀ t₀ l' t := by
  obtain ⟨k,y,s,a,b,c⟩ := d
  exact ⟨k,y,s,a,le.trans b,c⟩

theorem Facts.next {i a : ℕ} (aN : a < N i) : σ i a ≤ σ i (a+1) := by
  rw [f.round i a aN]
  have : (0:ℝ) < 2^i := by positivity
  linarith [mul_pos f.A0 this]

theorem Facts.within {i a : ℕ} (aN : a ≤ N i) : ∀ m, a+m = N i → σ i a ≤ σ (i+1) 0 := by
  intro m
  induction m generalizing a with
  | zero => intro e; rw [f.phase,← e,add_zero]
  | succ m ih => intro e; exact (f.next (show a < N i by omega)).trans (ih (by omega) (by omega))

/-- One scale with at least one unspoiled round. -/
theorem Facts.scale {i : ℕ} (iK : i ≤ K) (tr : Track h K L E z₀ t₀ i (σ i 0))
    (one : ∃ a < N i, good i a) :
    Track h K L E z₀ t₀ (i+1) (σ (i+1) 0) ∨ Done h K D E reach z₀ t₀ (σ (i+1) 0) := by
  have run : ∀ a ≤ N i, (Track h K L E z₀ t₀ i (σ i a) ∧
      ((∃ a' < a, good i a') → Track h K L E z₀ t₀ (i+1) (σ i a))) ∨
        Done h K D E reach z₀ t₀ (σ i a) := by
    intro a
    induction a with
    | zero => exact fun _ => Or.inl ⟨tr,fun ⟨_,b,_⟩ => absurd b (Nat.not_lt_zero _)⟩
    | succ a ih =>
      intro le
      have aN : a < N i := le
      rcases ih aN.le with ⟨low,up⟩|d
      swap
      · exact Or.inr (d.later (f.next aN))
      by_cases old : ∃ a' < a, good i a'
      · rcases f.step iK aN (Nat.le_succ i) (up old) with ⟨go,_⟩|d
        · exact Or.inl ⟨go.lower (Nat.le_succ i),fun _ => go⟩
        · exact Or.inr d
      · rcases f.step iK aN le_rfl low with ⟨go,rise⟩|d
        · refine Or.inl ⟨go,fun ⟨a',l,g⟩ => rise ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp l with l|rfl
          · exact absurd ⟨a',l,g⟩ old
          · exact g
        · exact Or.inr d
  rw [f.phase]
  rcases run (N i) le_rfl with ⟨_,up⟩|d
  · exact Or.inl (up one)
  · exact Or.inr d

/-- The climb. Every scale has an unspoiled round, so a home with more than K digits comes near. -/
theorem Facts.climb {i₀ : ℕ} {z : ℝ} (seed : h.home i₀ z (σ 0 0)) (low : i₀ ≤ K)
    (near : |z-z₀| ≤ E*2^i₀) (one : ∀ i ≤ K, ∃ a < N i, good i a) :
    Done h K D E reach z₀ t₀ (σ (K+1) 0) := by
  have e := E0 f
  have go : ∀ i ≤ K+1, Track h K L E z₀ t₀ i (σ i 0) ∨ Done h K D E reach z₀ t₀ (σ i 0) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine Or.inl ⟨i₀,z,σ 0 0,seed,Nat.zero_le _,low,f.start,le_rfl,?_,?_⟩
      · have : (0:ℝ) < 2^i₀ := by positivity
        linarith [mul_pos (f.A0.trans f.room) this]
      · have := mul_nonneg e (show 0 ≤ σ 0 0-t₀ by linarith [f.start])
        linarith
    | succ i ih =>
      intro le
      have iK : i ≤ K := by omega
      rcases ih (by omega) with t|d
      · exact f.scale iK t (one i iK)
      · refine Or.inr (d.later ?_)
        exact f.within (Nat.zero_le _) (N i) (zero_add _)
  rcases go (K+1) le_rfl with ⟨k,_,_,_,a,b,_⟩|d
  · omega
  · exact d
end Gacs.Paper.Race.Ascent
#print axioms Gacs.Paper.Race.Ascent.Facts.climb
