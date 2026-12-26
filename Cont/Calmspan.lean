module

public import Cont.Endroot

/-! **A calm stretch of a row.** -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m g R s : ℕ} {lo : Time} {κ : ℕ → ℤ → Prop}

theorem band_le {x g : ℕ} (e : ℤ) (h : x ≤ g) : (x:ℤ) ≤ |e|+g := by have := abs_nonneg e; omega

theorem low_point {U Q x B M1 r : ℕ} (near : nearly U r x B) (r1 : r ≤ 13+Q) (xU : x < U) (BM : B+M1 < U) (hi : x+M1 < U)
    (hM : M1 = 11000000000000*Q) (two : 2 ≤ Q) (_low : 4*B ≤ U) : x ≤ B+Q+20 := by
  obtain ⟨t,t1,t2,h⟩ := near.cases xU (by omega) (by omega)
  omega

theorem mid_point {U Q x B M1 r : ℕ} (near : nearly U r x B) (r1 : r ≤ 9000000000000*Q+8+Q) (xU : x < U) (BM : B+M1 < U)
    (hM : M1 = 11000000000000*Q) (size : 200000000000000*Q ≤ U) (two : 2 ≤ Q) (mid : ¬4*B ≤ U) : x+13300000000*Q ≤ U := by
  obtain ⟨t,t1,t2,h⟩ := near.cases xU (by omega) (by omega)
  omega

/-- **After a turn the row is in a low band** for an upper dwell. -/
theorem Window.young_band {w₀ i g : ℕ} (W : Window j z a N) (hg : g = j.s.Q+3) (T : Thaws j z a N) (R : Rowsites j z a N) (size : 1000 ≤ j.s.Q) (late : 43*highN j.s ≤ w₀)
    (wi : w₀+2819*highN j.s ≤ i) (row : ∀ i', w₀ ≤ i' → i' ≤ i → whole j z a i') (y : young j z a i) (iN : i+highN j.s ≤ N) :
    ∀ n, i ≤ n → n ≤ i+highN j.s → ∀ k, claim j z k (date a n) → (rowAge j z a k n:ℤ) ≤ |k-center j.s|+g := by
  have rat := ratio j.s
  have F := W.young_fresh T R size late wi row y
  intro n n1 n2 k c
  have rg := claim_range c
  have w := (F n n1 (by omega) (by omega)).1
  have sl := W.slow_by (ext_site (R k rg.1 rg.2)) (m := i) (n := n) (r := 3) (by omega) rg.1 rg.2 n1 (by omega)
    (fun i'' x' x'' => whole.claims (w i'' (by omega) x'') rg.1 rg.2)
    (fun i'' x' x'' => T w₀ i'' (by omega) (by omega) (fun q x' y' => w q x' (by omega)) k rg.1 rg.2) (by omega)
  have yy := y.1 k rg.1 rg.2
  exact band_le _ (by omega)

/-- The time of the search for a calm start. -/
def calmN (j : Stage p d) : ℕ := burst j+10*highN j.s+j.s.Q*(266*highN j.s)+warmup j+Window.seekN j+2830*highN j.s+roundM j (11000000000000*j.s.Q)

/-- **A long whole stretch leads to a calm stretch.** -/
theorem Clean.calms_whole {r M x : ℕ} (C : Clean j z a N) (K : 4096 ≤ j.s.plan.K) (wide : 160000000000000000 ≤ j.s.Q)
    (W : Window j z (a+r) (warmup j+M)) (R' : Rowsites j z (a+r) (warmup j+M)) (A' : armSites j z (a+r) (warmup j+M))
    (T : Thaws j z (a+r) (warmup j+M)) (r1 : highN j.s ≤ r) (late : j.s.Q*(266*highN j.s) ≤ x)
    (wh' : ∀ i, x ≤ i → i ≤ x+2822*highN j.s → whole j z (a+r) i)
    (room : x+2825*highN j.s+roundM j (11000000000000*j.s.Q)+spanN j ≤ warmup j+M) (fitN : r+(warmup j+M)+spanN j ≤ N) :
    ∃ s, highN j.s ≤ s ∧ s ≤ r+(warmup j+M) ∧ ∀ n, s ≤ n → n ≤ s+spanN j → calmRow j z a n := by
  have H := highN_pos j
  have two := two_le j
  have hq := Nat.mul_le_mul_right (highN j.s) wide
  have hE : j.s.Q*(266*highN j.s) = 266*(j.s.Q*highN j.s) := by ring
  have size := (period_size C.fund K).1
  have cf := compute_far C.fund K
  have ec : center j.s = ((j.s.Q/2:ℕ):ℤ) := by unfold center; omega
  obtain ⟨M1,hM1⟩ : ∃ M1, M1 = 11000000000000*j.s.Q := ⟨_,rfl⟩
  rw [← hM1] at room
  have rm : 2819*highN j.s ≤ roundM j M1 := by unfold roundM; omega
  have of_bare (s : ℕ) (s1 : highN j.s ≤ s) (s2 : s ≤ r+(warmup j+M)) (h : ∀ i, s ≤ i → i ≤ s+highN j.s → bare j z (date a i)) :
      ∃ s, highN j.s ≤ s ∧ s ≤ r+(warmup j+M) ∧ ∀ n, s ≤ n → n ≤ s+spanN j → calmRow j z a n :=
    ⟨s,s1,s2,C.calm_of_band K (g := 0) s1 (by omega) (by omega) fun i x y k c => (h i x y k c).elim⟩
  have ra (k : ℤ) (n : ℕ) : rowAge j z (a+r) k n = rowAge j z a k (r+n) := by unfold rowAge; rw [SteadyBirth.date_shift]
  -- the claims of a date of the window
  have back {i : ℕ} {k : ℤ} (ri : r ≤ i) (c : claim j z k (date a i)) : claim j z k (date (a+r) (i-r)) := by
    rwa [SteadyBirth.date_shift,show r+(i-r) = i by omega]
  by_cases high : ∃ i, x+2819*highN j.s ≤ i ∧ i ≤ x+2821*highN j.s ∧ ∃ k : ℤ, 0 ≤ k ∧ k < j.s.Q ∧ j.s.U ≤ rowAge j z (a+r) k i+M1
  · obtain ⟨i,i1,i2,k,k0,kQ,hi⟩ := high
    rcases W.round_far T A' (fun x => ext_site (R' _ (exit_span (by omega) x).1 (exit_span (by omega) x).2.1)) wide (w₀ := i-2819*highN j.s) (M := M1) (by omega) (by omega)
      (by omega) (by omega) (k := k) k0 kQ (by rw [show i-2819*highN j.s+2819*highN j.s = i by omega]; exact hi)
      (fun i' x' y' => wh' i' (by omega) (by omega)) (by omega) with ⟨i',e1,e2,y,wi⟩|br
    · obtain ⟨g,hg⟩ : ∃ g, g = j.s.Q+3 := ⟨_,rfl⟩
      have F := W.young_band hg T R' (w₀ := i'-2819*highN j.s) (i := i') (by omega) (by omega) (by omega) (fun i'' x' x'' => wi i'' (by omega) x'') y (by omega)
      refine ⟨r+i',by omega,by omega,C.calm_of_band K (g := g) (by omega) (by omega) (by omega) fun n n1 n2 k c => ?_⟩
      have := F (n-r) (by omega) (by omega) k (back (by omega) c)
      rw [ra,show r+(n-r) = n by omega] at this
      exact .inl this
    · refine of_bare (r+(i-2819*highN j.s+roundM j M1)) (by omega) (by omega) fun n n1 n2 => ?_
      obtain ⟨n,rfl⟩ : ∃ e, n = r+e := ⟨n-r,by omega⟩
      rw [← SteadyBirth.date_shift]
      exact br n (by omega) (by omega)
  push Not at high
  obtain ⟨c,hc⟩ : ∃ c, c = x+2819*highN j.s := ⟨_,rfl⟩
  have wc := wh' c (by omega) (by omega)
  obtain ⟨B,hB⟩ : ∃ B, B = rowAge j z (a+r) (center j.s) c := ⟨_,rfl⟩
  have Bl : B+M1 < j.s.U := by rw [hB]; exact high c (by omega) (by omega) _ (by omega) (by omega)
  -- every age comes from the centre at the date c
  have from_c (n : ℕ) (n1 : c ≤ n) (n2 : n ≤ warmup j+M) (k : ℤ) (on : claim j z k (date (a+r) n)) :
      nearly j.s.U (driftN j c n+j.s.Q) (rowAge j z (a+r) k n) B := by
    obtain ⟨k',on',nx⟩ := W.age_from (s := c) (by omega) n n1 n2 k on
    have rg := claim_range on'
    have := abs_cases (k'-center j.s)
    rw [hB]
    exact nx.trans (wc.near j.s.Q k' rg.1 rg.2 (by omega))
  by_cases lowB : 4*B ≤ j.s.U
  · refine ⟨r+c,by omega,by omega,C.calm_of_band K (g := B+j.s.Q+20) (by omega) (by omega) (by omega) fun n n1 n2 k on => ?_⟩
    have rg := claim_range on
    left
    have near := from_c (n-r) (by omega) (by omega) k (back (by omega) on)
    have hi := high (n-r) (by omega) (by omega) k rg.1 rg.2
    have dr : driftN j c (n-r) ≤ 13 := by
      unfold driftN
      have := lag_count j (n := n-r-c) (q := 1) (by omega)
      omega
    have := low_point near (Nat.add_le_add_right dr _) (age_top j z (a+r) k (n-r)) Bl hi hM1 two lowB
    rw [ra,show r+(n-r) = n by omega] at this
    exact band_le _ this
  · refine ⟨r+c,by omega,by omega,fun n n1 n2 k on => .inl ?_⟩
    have near := from_c (n-r) (by omega) (by omega) k (back (by omega) on)
    have dr : driftN j c (n-r) ≤ 9000000000000*j.s.Q+8 := by
      have := span_count j (n := n-r-c) (by omega)
      unfold driftN
      omega
    have := mid_point near (Nat.add_le_add_right dr _) (age_top j z (a+r) k (n-r)) Bl hM1 size two lowB
    rw [ra,show r+(n-r) = n by omega] at this
    exact this

/-- **A calm stretch.** Whatever the row is doing, soon it is calm for a long time. -/
theorem Clean.calms (C : Clean j z a N) (A : armSites j z a N) (dry : j.rimClear z lo (date a N)) (l : lo+j.s.high < date a 0)
    (K : 4096 ≤ j.s.plan.K) (wide : 160000000000000000 ≤ j.s.Q) (long : calmN j+2*spanN j ≤ N) :
    ∃ s, highN j.s ≤ s ∧ s ≤ calmN j+spanN j ∧ ∀ n, s ≤ n → n ≤ s+spanN j → calmRow j z a n := by
  have H := highN_pos j
  have two := two_le j
  have wu : warmup j = 50*highN j.s := rfl
  have bu : burst j = 533*(j.s.Q*highN j.s)+267*highN j.s := rfl
  have hq := Nat.mul_le_mul_right (highN j.s) wide
  have size := (period_size C.fund K).1
  have cf := compute_far C.fund K
  have ec : center j.s = ((j.s.Q/2:ℕ):ℤ) := by unfold center; omega
  obtain ⟨M1,hM1⟩ : ∃ M1, M1 = 11000000000000*j.s.Q := ⟨_,rfl⟩
  have rm : 2819*highN j.s ≤ roundM j M1 := by unfold roundM; omega
  have cN : calmN j = burst j+10*highN j.s+j.s.Q*(266*highN j.s)+warmup j+Window.seekN j+2830*highN j.s+roundM j M1 := by rw [hM1]; rfl
  obtain ⟨E,hE⟩ : ∃ E, E = j.s.Q*(266*highN j.s) := ⟨_,rfl⟩
  rw [← hE] at cN
  have sp : 100*highN j.s ≤ spanN j := by unfold spanN; omega
  -- a bare upper dwell is enough
  have of_bare (s : ℕ) (s1 : highN j.s ≤ s) (s2 : s ≤ calmN j+spanN j) (h : ∀ i, s ≤ i → i ≤ s+highN j.s → bare j z (date a i)) :
      ∃ s, highN j.s ≤ s ∧ s ≤ calmN j+spanN j ∧ ∀ n, s ≤ n → n ≤ s+spanN j → calmRow j z a n :=
    ⟨s,s1,s2,C.calm_of_band K (g := 0) s1 (by omega) (by omega) fun i x y k c => (h i x y k c).elim⟩
  by_cases ex : ∃ h, burst j+2*highN j.s ≤ h ∧ h ≤ calmN j+spanN j ∧ hot j z a h
  · obtain ⟨h,h1,h2,on⟩ := ex
    refine of_bare (h-burst j-highN j.s) (by omega) (by omega) fun i x y => ?_
    have P := (C.part (m := h-burst j-highN j.s) (n := burst j+highN j.s) (by omega)).rowsites
    have on' : hot j z (a+(h-burst j-highN j.s)) (burst j+highN j.s) := hot_shift.mpr (by
      rwa [show h-burst j-highN j.s+(burst j+highN j.s) = h by omega])
    intro k
    have := P.before (m := i-(h-burst j-highN j.s)) (by unfold reachN; omega) le_rfl on' (by omega) k
    rwa [SteadyBirth.date_shift,show h-burst j-highN j.s+(i-(h-burst j-highN j.s)) = i by omega] at this
  have no (h : ℕ) (h1 : burst j+2*highN j.s ≤ h) (h2 : h ≤ calmN j+spanN j) : ¬hot j z a h := fun on => ex ⟨h,h1,h2,on⟩
  obtain ⟨r,hr⟩ : ∃ r, r = burst j+3*highN j.s := ⟨_,rfl⟩
  obtain ⟨M,hM⟩ : ∃ M, calmN j+spanN j = r+(warmup j+M) := ⟨calmN j+spanN j-r-warmup j,by omega⟩
  have W : Window j z (a+r) (warmup j+M) := (C.dry (m := r) (n := warmup j+M) (by omega) (by omega) fun i x y => no i (by omega) (by omega)).window
  have R' : Rowsites j z (a+r) (warmup j+M) := (C.part (m := r) (n := warmup j+M) (by omega)).rowsites
  have A' : armSites j z (a+r) (warmup j+M) := fun b k kQ => site_trunc (A.shift (r := r) (by omega) b k kQ) (by omega)
  have eN : date (a+r) (warmup j+M) ≤ date a N := by rw [SteadyBirth.date_shift]; exact date_le.mpr (by omega)
  have T : Thaws j z (a+r) (warmup j+M) := thaws_of (lo := lo) (fun x q v h h' => dry x q v h (h'.trans eN)) (l.trans_le (by
    rw [SteadyBirth.date_shift]; exact date_le.mpr (by omega)))
  obtain ⟨M',hM'⟩ : ∃ M', calmN j+spanN j = (r+(E+highN j.s))+(warmup j+M') := ⟨calmN j+spanN j-(r+(E+highN j.s))-warmup j,by omega⟩
  obtain ⟨q,q1,q2,q3,h⟩ := (C.dry (m := r+(E+highN j.s)) (n := warmup j+M') (by omega) (by omega) fun i x y => no i (by omega) (by omega)).window.long_or_bare
    wide (S := 2822*highN j.s) (by omega) (by omega)
  rcases h with wh|br
  swap
  · refine of_bare (r+(E+highN j.s)+q) (by omega) (by omega) fun i x y => ?_
    obtain ⟨i,rfl⟩ : ∃ e, i = r+(E+highN j.s)+e := ⟨i-(r+(E+highN j.s)),by omega⟩
    rw [← SteadyBirth.date_shift]
    exact br i (by omega) (by omega)
  obtain ⟨x,hx⟩ : ∃ x, x = E+highN j.s+q := ⟨_,rfl⟩
  have wh' : ∀ i, x ≤ i → i ≤ x+2822*highN j.s → whole j z (a+r) i := fun i x1 y1 => by
    obtain ⟨e,rfl⟩ : ∃ e, i = E+highN j.s+e := ⟨i-(E+highN j.s),by omega⟩
    have := whole_shift.mp (wh e (by omega) (by omega))
    exact whole_shift.mpr (by rwa [← Nat.add_assoc])
  obtain ⟨s,s1,s2,h⟩ := C.calms_whole K wide W R' A' T (by omega) (by omega) wh' (by rw [← hM1]; omega) (by omega)
  exact ⟨s,s1,by omega,h⟩

end
end Gacs.Paper.SteadyBirth
