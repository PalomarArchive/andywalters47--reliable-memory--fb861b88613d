module

public import Cont.Tallm
public import Cont.Opening
public import Cont.Budget
public import Cont.Scarage

/-! **The short opening.** A clean strip without conversions whose claims are all near the turn of the period. It is bare soon, or its row
is whole near the beginning of its period, soon: the time is 132 upper dwells for each age which the row was short of the turn. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m : ℕ} {m₀ T M w₀ : ℕ} {lo : Time}

/-- The dates of one round from a high row on. -/
def roundM (j : Stage p d) (M : ℕ) : ℕ := 2819*highN j.s+passM j (M+j.s.Q)+(cutN j+mendN j)

theorem Window.round_far (W : Window j z a (warmup j+N)) (T : Thaws j z a (warmup j+N)) (sites : armSites j z a (warmup j+N))
    (S : ∀ x, Ext.Site j (pt j z (exitSite j x)) a (warmup j+N)) (wide : 160000000000000000 ≤ j.s.Q) (late : j.s.Q*(266*highN j.s) ≤ w₀)
    (far : 14000000000*j.s.Q ≤ M) (roomU : M+11*j.s.Q < j.s.U) (above : j.s.compute+M+272*j.s.Q < j.s.U)
    (k0 : 0 ≤ k) (kQ : k < j.s.Q) (high : j.s.U ≤ rowAge j z a k (w₀+2819*highN j.s)+M)
    (row : ∀ i, w₀ ≤ i → i ≤ w₀+2819*highN j.s → whole j z a i) (room : w₀+roundM j M ≤ warmup j+N) :
    (∃ i, w₀+2819*highN j.s ≤ i ∧ i ≤ w₀+roundM j M ∧ young j z a i ∧ ∀ i', i ≤ i'+2819*highN j.s → i' ≤ i → whole j z a i') ∨
      ∀ m, w₀+roundM j M ≤ m → m ≤ warmup j+N → bare j z (date a m) := by
  have H := highN_pos j
  have hc := heal_cut (j := j) wide
  have h43 : 43*highN j.s ≤ w₀ := (by nlinarith : 43*highN j.s ≤ j.s.Q*(266*highN j.s)).trans late
  obtain ⟨m₀,hm⟩ : ∃ m₀, m₀ = w₀+2819*highN j.s := ⟨_,rfl⟩
  unfold roundM at *
  by_cases all : ∀ i, w₀ ≤ i → i ≤ m₀+passM j (M+j.s.Q) → whole j z a i
  · left
    obtain ⟨i,x,y,h⟩ := rolls_high_far far roomU above (W.trunc (N' := m₀+passM j (M+j.s.Q)) (by omega)) (m₀ := m₀) (by omega) (by omega) (fun i mi => all i (by omega))
      (fun i mi iN => T w₀ i (by omega) (by omega) fun i' x y => all i' x (by omega))
      (fun b k kQ => site_trunc (sites b k kQ) (by omega)) k0 kQ (by rw [hm]; exact high) le_rfl
    exact ⟨i,by omega,by omega,h,fun i' x' y' => all i' (by omega) (by omega)⟩
  push Not at all
  have ex : ∃ i, w₀ ≤ i ∧ i ≤ m₀+passM j (M+j.s.Q) ∧ ¬whole j z a i := all
  obtain ⟨x,y,h⟩ := Nat.find_spec ex
  have before := fun i h => Nat.find_min ex (m := i) h
  generalize Nat.find ex = c at *
  have mc : m₀ < c := by
    by_contra! q
    exact h (row c x (by omega))
  obtain ⟨b,rfl⟩ : ∃ b, c = b+1 := ⟨c-1,by omega⟩
  have rows : ∀ i, w₀ ≤ i → i ≤ b → whole j z a i := fun i wi iN => by
    by_contra q
    exact before i (by omega) ⟨wi,by omega,q⟩
  obtain ⟨x',off⟩ := W.breaks h43 (by omega) (by omega) rows (by omega) h
  rcases W.heals T sites S wide h43 (by omega) (by omega) rows off (by omega) with ⟨i,x,y,yg,wh⟩|bare
  · exact .inl ⟨i,by omega,by omega,yg,fun i' x' y' => wh i' x' y'⟩
  · exact .inr fun m x y => bare m (by omega) y

theorem compute_far (F : funded j.s) (K : 4096 ≤ j.s.plan.K) : j.s.compute+100000000000000*j.s.Q ≤ j.s.U := by
  have h : 2*(shrinkAges+expandAges) ≤ j.s.plan.R*j.s.next.P := F
  have c2 : 2*(shrinkAges+expandAges) = 26400000000 := by decide
  rw [c2] at h
  obtain ⟨X,eX⟩ : ∃ X, X = j.s.plan.R*j.s.next.P*j.s.Q := ⟨_,rfl⟩
  have X1 : 26400000000*j.s.Q ≤ X := by rw [eX]; exact Nat.mul_le_mul_right _ h
  have eU : j.s.U = (2*j.s.plan.K+1)*X+13*j.s.Q := by
    rw [eX]
    unfold Level.U Level.stop Level.growing Level.process Level.compute
    ring
  have eC : j.s.compute = j.s.plan.K*X := by
    rw [eX]
    unfold Level.compute
    ring
  have k := Nat.mul_le_mul_right X K
  have e2 : (2*j.s.plan.K+1)*X = j.s.plan.K*X+j.s.plan.K*X+X := by ring
  omega

/-- The limit of the ages near the turn. -/
def turnN (j : Stage p d) : ℕ := 34000000000000*j.s.Q

/-- The time of the short opening. -/
def shortN (j : Stage p d) : ℕ := j.s.Q*(266*highN j.s)+3*highN j.s+warmup j+Window.seekN j+roundM j (turnN j)

theorem Clean.opening_short (C : Clean j z a N) (A : armSites j z a N) (dry : j.rimClear z lo (date a N)) (l : lo+j.s.high < date a 0)
    (K : 4096 ≤ j.s.plan.K) (wide : 160000000000000000 ≤ j.s.Q) (long : shortN j+3*highN j.s ≤ N) (no : ∀ h ≤ N, ¬hot j z a h)
    (start : ∀ k, claim j z k (date a (2*highN j.s)) → nearly j.s.U (33000000000000*j.s.Q) (rowAge j z a k (2*highN j.s)) 0) :
    (∀ i, shortN j ≤ i → i ≤ N → bare j z (date a i)) ∨
      (∃ i, highN j.s ≤ i ∧ i ≤ shortN j ∧ Nineteen.settled j.r j.h z (date a (i+2*highN j.s))) ∨
      ∃ i, highN j.s ≤ i ∧ i ≤ shortN j ∧ (∀ i', i ≤ i' → i' ≤ i+2*highN j.s → whole j z a i' ∧
        ∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k i'+1 < j.s.U) ∧ rowAge j z a (center j.s) i ≤ turnN j := by
  have H := highN_pos j
  have wu : warmup j = 50*highN j.s := rfl
  have hq := Nat.mul_le_mul_right (highN j.s) wide
  have hE : j.s.Q*(266*highN j.s) = 266*(j.s.Q*highN j.s) := by ring
  have eT : turnN j = 34000000000000*j.s.Q := rfl
  unfold shortN at *
  obtain ⟨E,hE'⟩ : ∃ E, E = j.s.Q*(266*highN j.s) := ⟨_,rfl⟩
  have sk : Window.seekN j = 98000000000*(j.s.Q*highN j.s) := rfl
  have rm : 2819*highN j.s ≤ roundM j (turnN j) := by unfold roundM; omega
  have near : ∀ i, 2*highN j.s ≤ i → i ≤ E+3000*highN j.s+Window.seekN j → i ≤ N → ∀ k, claim j z k (date a i) →
      rowAge j z a k i ≤ turnN j ∨ j.s.U ≤ rowAge j z a k i+turnN j := fun i i1 i2 iN k on => by
    obtain ⟨x,hx,nx⟩ := C.loose.age_from (s := 2*highN j.s) le_rfl i i1 iN k on
    have dr : driftN j (2*highN j.s) i ≤ 500000000000*j.s.Q := by
      unfold driftN
      have := lag_count j (n := i-2*highN j.s) (q := 98000000266*j.s.Q+3000) (by
        have : (98000000266*j.s.Q+3000)*highN j.s = 98000000266*(j.s.Q*highN j.s)+3000*highN j.s := by ring
        omega)
      omega
    have n0 : nearly j.s.U (driftN j (2*highN j.s) i+33000000000000*j.s.Q) (rowAge j z a k i) 0 := by
      rcases hx with rfl|⟨k',on',rfl⟩
      · exact nx.mono (Nat.le_add_right _ _)
      · exact nx.trans (start k' on')
    have pos := (period_size C.fund K).1
    obtain ⟨t,t1,t2,h⟩ := n0.cases (age_top j z a k i) (by omega) (by omega)
    have := age_top j z a k i
    omega
  -- the window from one upper dwell on
  obtain ⟨M,hM⟩ : ∃ M, N = highN j.s+(warmup j+M) := ⟨N-highN j.s-warmup j,by omega⟩
  have W : Window j z (a+highN j.s) (warmup j+M) := (C.dry (m := highN j.s) (n := warmup j+M) le_rfl hM.ge fun i _ y => no i (by omega)).window
  have R := C.rowsites
  have R' : Rowsites j z (a+highN j.s) (warmup j+M) := fun k k0 kQ => by
    have P := (C.part (m := highN j.s) (n := warmup j+M) hM.ge).rowsites
    exact P k k0 kQ
  have A' : armSites j z (a+highN j.s) (warmup j+M) := by
    have := A.shift (r := highN j.s) (by omega)
    rwa [show N-highN j.s = warmup j+M by omega] at this
  have eN : date (a+highN j.s) (warmup j+M) = date a N := by rw [SteadyBirth.date_shift,hM]
  have T : Thaws j z (a+highN j.s) (warmup j+M) := thaws_of (lo := lo) (by rw [eN]; exact dry) (l.trans_le (by
    rw [SteadyBirth.date_shift]; exact date_le.mpr (by omega)))
  -- a long whole stretch, or bare
  obtain ⟨M',hM'⟩ : ∃ M', N = (E+2*highN j.s)+(warmup j+M') := ⟨N-(E+2*highN j.s)-warmup j,by omega⟩
  obtain ⟨q,q1,q2,q3,h⟩ := (C.dry (m := E+2*highN j.s) (n := warmup j+M') (by omega) hM'.ge fun i _ y => no i (by omega)).window.long_or_bare
    wide (S := 2821*highN j.s) (by omega) (by omega)
  rcases h with wh|br
  swap
  · refine .inl fun i x y => ?_
    obtain ⟨i,rfl⟩ : ∃ r, i = E+2*highN j.s+r := ⟨i-(E+2*highN j.s),by omega⟩
    rw [← SteadyBirth.date_shift]
    exact br i (by omega) (by omega)
  have two := two_le j
  have ec : center j.s = ((j.s.Q/2:ℕ):ℤ) := by unfold center; omega
  have wh0 : ∀ i, E+2*highN j.s+q ≤ i → i ≤ E+2*highN j.s+q+2821*highN j.s → whole j z a i := fun i x y => by
    obtain ⟨r,rfl⟩ : ∃ r, i = E+2*highN j.s+r := ⟨i-(E+2*highN j.s),by omega⟩
    exact whole_shift.mp (wh r (by omega) (by omega))
  have wh' : ∀ i, E+highN j.s+q ≤ i → i ≤ E+highN j.s+q+2819*highN j.s → whole j z (a+highN j.s) i := fun i x y =>
    whole_shift.mpr (wh0 _ (by omega) (by omega))
  have cl {k : ℤ} (k0 : 0 ≤ k) (kQ : k < j.s.Q) := (wh0 (E+2*highN j.s+q+2819*highN j.s) (by omega) (by omega)).claims k0 kQ
  -- the ages at the end of the whole stretch
  by_cases all : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k (E+2*highN j.s+q+2819*highN j.s) ≤ turnN j
  · refine .inr (.inr ⟨E+2*highN j.s+q+2819*highN j.s,by omega,by omega,fun i' x y => ⟨wh0 i' (by omega) (by omega),fun k k0 kQ => ?_⟩,
      all _ (by omega) (by omega)⟩)
    have pos := (period_size C.fund K).1
    have rat := ratio j.s
    obtain ⟨r,rfl⟩ : ∃ r, i' = highN j.s+r := ⟨i'-highN j.s,by omega⟩
    have wr : ∀ i, E+highN j.s+q ≤ i → i ≤ r → whole j z (a+highN j.s) i := fun i x _ => whole_shift.mpr (wh0 _ (by omega) (by omega))
    have g := W.slow_by (m := E+highN j.s+q+2819*highN j.s) (n := r) (r := 3) (ext_site (R' k k0 kQ)) (by omega) k0 kQ (by omega) (by omega)
      (fun i' x _ => whole.claims (wr i' (by omega) (by omega)) k0 kQ)
      (fun i' x _ => T (E+highN j.s+q) i' (by omega) (by omega) (fun q' x' _ => wr q' x' (by omega)) k k0 kQ) (by omega)
    have a1 := all k k0 kQ
    unfold rowAge at g a1 ⊢
    rw [SteadyBirth.date_shift,SteadyBirth.date_shift,show highN j.s+(E+highN j.s+q+2819*highN j.s) = E+2*highN j.s+q+2819*highN j.s by omega] at g
    omega
  push Not at all
  obtain ⟨k,k0,kQ,big⟩ := all
  have high := (near (E+2*highN j.s+q+2819*highN j.s) (by omega) (by omega) (by omega) _ (cl k0 kQ)).resolve_left (by omega)
  have cf := compute_far C.fund K
  have eA : rowAge j z (a+highN j.s) k (E+highN j.s+q+2819*highN j.s) = rowAge j z a k (E+2*highN j.s+q+2819*highN j.s) := by
    unfold rowAge
    rw [SteadyBirth.date_shift,show highN j.s+(E+highN j.s+q+2819*highN j.s) = E+2*highN j.s+q+2819*highN j.s by omega]
  rcases W.round_far T A' (fun x => ext_site (R' _ (exit_span (by omega) x).1 (exit_span (by omega) x).2.1)) wide (w₀ := E+highN j.s+q) (M := turnN j) (by omega) (by omega)
    (by omega) (by omega) (k := k) k0 kQ (by rw [eA]; exact high) wh' (by omega) with
    ⟨i,i1,i2,y,wi⟩|br
  · right; left
    have F := W.young_settled T R' (w₀ := i-2819*highN j.s) (i := i) (by omega) (by omega) (by omega) (fun i' x x' => wi i' (by omega) x') y (by omega)
    refine ⟨highN j.s+i,by omega,by omega,?_⟩
    rw [SteadyBirth.date_shift,← add_assoc] at F
    exact F
  · refine .inl fun i x y => ?_
    obtain ⟨i,rfl⟩ : ∃ r, i = highN j.s+r := ⟨i-highN j.s,by omega⟩
    rw [← SteadyBirth.date_shift]
    exact br i (by omega) (by omega)

/-- The short opening takes less than 3·10¹⁵ colony widths of upper dwells. -/
theorem short_time (F : funded j.s) (wide : 160000000000000000 ≤ j.s.Q) : shortN j+10*highN j.s ≤ 4700000000000000*(j.s.Q*highN j.s) := by
  have hq := Nat.mul_le_mul_right (highN j.s) wide
  have g := grow_place F
  have B := big_age F
  have two := two_le j
  have eq : j.s.U-2-(growAt j.s-j.s.Q) ≤ 13200000001*j.s.Q := by omega
  have t : topN j ≤ (132*(13200000001*j.s.Q)+737*j.s.Q+2)*highN j.s := Nat.mul_le_mul_right _ (by omega)
  have e1 : (132*(13200000001*j.s.Q)+737*j.s.Q+2)*highN j.s = 1742400000869*(j.s.Q*highN j.s)+2*highN j.s := by ring
  have e2 : (132*(turnN j+j.s.Q)+737*j.s.Q+2)*highN j.s = 4488000000000869*(j.s.Q*highN j.s)+2*highN j.s := by unfold turnN; ring
  have e3 : (j.s.Q+1)*(136*highN j.s) = 136*(j.s.Q*highN j.s)+136*highN j.s := by ring
  have e4 : j.s.Q*(266*highN j.s) = 266*(j.s.Q*highN j.s) := by ring
  have wu : warmup j = 50*highN j.s := rfl
  have sk : Window.seekN j = 98000000000*(j.s.Q*highN j.s) := rfl
  have ct : cutN j = 1000000000*(j.s.Q*highN j.s) := rfl
  have hl : healN j = 8151000000000*highN j.s := rfl
  unfold shortN roundM mendN passM passN topM
  rw [e2,e3,e4,wu,sk,ct,hl]
  rw [e1] at t
  omega

end
end Gacs.Paper.SteadyBirth
