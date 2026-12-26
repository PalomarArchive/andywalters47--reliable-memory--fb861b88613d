module

public import Gacs.Paper.S21.Endgame

/-! The end of the proof on a ring of N cells (paper pp. 219-220).
`stays`: once the whole space is blue, only damage can change it.
`noise_term`: damage at the last level that fits costs at most ε^h0(N,c₂).
`start_term`: failing to organise by that level costs at most N^(-c).
`uncovered`: the printed bound has no room for a cost that depends on N only. -/

@[expose] public section

namespace Gacs.Paper.RingEnd

open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section

def h0 (N : ℕ) (c : ℝ) : ℝ := c ^ Real.sqrt (Real.log N)

section Stays
variable {b : Bottom} (u : Image b) (w : Sample b) (s : Strong.Word 1) (n : ℕ)

/-- A space that is blue everywhere stays blue until there is damage. -/
theorem stays (l : lasts u w s n) {a : ℕ} (late : upper b.plan.R n ≤ a)
    (all : ∀ y, blue u w s n a y) (t : ℕ) (le : a ≤ t)
    (clean : ∀ (y : ℤ) (r : Time), (a:Time) < r+((Twelve.span₀+12)*upper b.plan.R n:ℕ) →
      r ≤ (t+3*upper b.plan.R n:ℕ) → Ten.point y r ∉ scars b n w) :
    ∀ x, blue u w s n t x := by
  have pos := (scales_pos b.plan.large n).2.2
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · exact all
    intro x
    let d := max a (t-upper b.plan.R n)
    have da : a ≤ d := le_max_left _ _
    have dt : d < t := max_lt lt (by omega)
    have near : t ≤ d+1*upper b.plan.R n := by
      have := le_max_right a (t-upper b.plan.R n)
      omega
    have before := ih d dt da fun y r p q => clean y r p (q.trans (by exact_mod_cast (by omega)))
    refine l x d t 1 (Or.inr (late.trans da)) dt near ?_ fun y _ => before y
    intro y _ r r₁ r₂
    refine clean y r ?_ r₁
    refine lt_of_le_of_lt ?_ (r₂.trans_le ?_)
    · exact_mod_cast (by omega : a ≤ t+3*upper b.plan.R n)
    · have e : (1+Twelve.span₀+11)*upper b.plan.R n = (Twelve.span₀+12)*upper b.plan.R n := by ring
      rw [e]
end Stays

variable (f : Layout)

/-- Width, in bodies, of the widest region priced at one level. -/
def W : ℕ := 3*C₁

theorem W_bounds : 1 ≤ W ∧ W ≤ 2*cost := by
  norm_num [W,C₁,C₂,Twelve.span₀,cost]

theorem B_pos (n : ℕ) : 0 < B f.R n := (scales_pos f.large n).1

theorem B_next (n : ℕ) : 2 * B f.R n ≤ B f.R (n+1) := by
  have q := (base_factors f.large n).1
  have r := f.large
  have := Nat.mul_le_mul_left (B f.R n) (show 2 ≤ Q f.R n by omega)
  change _ ≤ B f.R n * Q f.R n
  omega

/-- The last level that fits. -/
theorem last_level {N : ℕ} (m : ℕ) (h : W*B f.R m ≤ N) :
    ∃ K, m ≤ K ∧ W*B f.R K ≤ N ∧ N < W*B f.R (K+1) := by
  have grow : ∀ k, k ≤ B f.R k := by
    intro k
    induction k with
    | zero => omega
    | succ k ih => have := B_next f k; have := B_pos f k; omega
  have ex : ∃ k, N < W*B f.R (m+k+1) := by
    refine ⟨N,?_⟩
    have a := grow (m+N+1)
    have b := Nat.le_mul_of_pos_left (B f.R (m+N+1)) W_bounds.1
    omega
  refine ⟨m+Nat.find ex,by omega,?_,Nat.find_spec ex⟩
  generalize e : Nat.find ex = i
  cases i with
  | zero => simpa using h
  | succ i => exact not_lt.mp (Nat.find_min ex (by omega : i < Nat.find ex))

theorem log_ring (hf : Ready f) {N K : ℕ} (p : 0 < N) (h : N < W*B f.R (K+1)) :
    2*Real.log N ≤ ((K:ℝ)+3)^2 * Real.log f.R := by
  have r : (1:ℝ) ≤ f.R := by exact_mod_cast (show 1 ≤ f.R by have := f.large; omega)
  have l := Real.log_nonneg r
  have sq : N^2 ≤ f.R^((K+1)*(K+4)+2) := by
    calc
      N^2 ≤ (f.R*B f.R (K+1))^2 :=
        Nat.pow_le_pow_left (h.le.trans (Nat.mul_le_mul_right _ (W_bounds.2.trans hf.large))) 2
      _ = _ := by rw [mul_pow,body1118]; ring
  have a := Real.log_le_log (by positivity : (0:ℝ) < (N:ℝ)^2) (by exact_mod_cast sq :
    (N:ℝ)^2 ≤ (f.R:ℝ)^((K+1)*(K+4)+2))
  rw [Real.log_pow,Real.log_pow] at a
  push_cast at a
  have k : (0:ℝ) ≤ K := by positivity
  nlinarith

/-- (21.24) and p. 220. Damage at the last level that fits, summed over the
bodies around the ring, for bottom noise ε. The analytic noise level is √ε. -/
theorem noise_term (hf : Ready f) : ∃ (c₂ δ : ℝ) (N₀ : ℕ), 1 < c₂ ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < N₀ ∧
    ∀ N, N₀ ≤ N → ∃ K, 1 ≤ K ∧ W*B f.R K ≤ N ∧ N < W*B f.R (K+1) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ δ → area f.R K^2 * error f.R (√ε) K ≤ ε ^ h0 N c₂ := by
  have r := f.large
  have L : 0 < Real.log f.R := Real.log_pos (by exact_mod_cast (show 1 < f.R by omega))
  let g : ℝ := 1/(2*√(Real.log f.R))
  have gp : 0 < g := by positivity
  have F := factor_ge r
  have Fp : 0 < factor f.R := by linarith
  refine ⟨2^g,min (threshold f.R^2) (1/(4*factor f.R)^4),W*B f.R 7,
    Real.one_lt_rpow (by norm_num) gp,lt_min (pow_pos (threshold_pos r) 2) (by positivity),?_,
    Nat.mul_pos W_bounds.1 (B_pos f 7),?_⟩
  · refine (min_le_right _ _).trans ((div_le_one (by positivity)).mpr ?_)
    exact one_le_pow₀ (by linarith)
  intro N hN
  obtain ⟨K,seven,lo,hi⟩ := last_level f 7 hN
  refine ⟨K,by omega,lo,hi,?_⟩
  intro ε p small
  have Np : 0 < N := (Nat.mul_pos W_bounds.1 (B_pos f 7)).trans_le hN
  have ε1 : ε ≤ 1/(4*factor f.R)^4 := small.trans (min_le_right _ _)
  have le1 : ε ≤ 1 := ε1.trans ((div_le_one (by positivity)).mpr (one_le_pow₀ (by linarith)))
  have η : 0 < √ε := Real.sqrt_pos.mpr p
  have weights : area f.R K^2 * error f.R (√ε) K ≤ normalized f.R (√ε) K := by
    have a := norm_covers r η K
    have w := weight_ge r K
    have e := (positive r η K).1
    have ar := area_ge r K
    refine le_trans ?_ a.1
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ e.le
    exact (pow_le_pow_left₀ (by linarith) w.2 2).trans (pow_le_pow_right₀ w.1 (by norm_num))
  let q : ℝ := ε^((1:ℝ)/4)
  have qp : 0 < q := Real.rpow_pos_of_pos p _
  have q4 : q^4 = ε := by
    rw [← Real.rpow_natCast,← Real.rpow_mul p.le]; norm_num
  have q2 : q^2 = √ε := by
    rw [← Real.rpow_natCast,← Real.rpow_mul p.le,Real.sqrt_eq_rpow]; norm_num
  have fq : 4*factor f.R*q ≤ 1 := by
    apply (pow_le_one_iff_of_nonneg (by positivity) (by norm_num : 4 ≠ 0)).mp
    rw [mul_pow,q4,mul_comm]
    exact (le_div_iff₀ (by positivity)).mp ε1
  have first : normalized f.R (√ε) 0 ≤ q := by
    have e : normalized f.R (√ε) 0 = 4*factor f.R*q*q := by
      rw [normalized,error,← q2]; unfold factor; ring
    rw [e]
    exact mul_le_of_le_one_left qp.le fq
  have deep : normalized f.R (√ε) K ≤ ε ^ ((2:ℝ)^K/4) := by
    refine (iterated r η K).trans ((pow_le_pow_left₀ (positive r η 0).2.2.le first _).trans ?_)
    rw [← Real.rpow_natCast,← Real.rpow_mul p.le]
    apply le_of_eq
    congr 1
    push_cast
    ring
  refine weights.trans (deep.trans (Real.rpow_le_rpow_of_exponent_ge p le1 ?_))
  have ln := log_ring f hf Np hi
  have root : √(Real.log N) ≤ ((K:ℝ)+3)*√(Real.log f.R) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt L.le]
    have : 0 ≤ Real.log N := Real.log_natCast_nonneg N
    linarith
  have expo : g*√(Real.log N) ≤ (K:ℝ)-2 := by
    have s := Real.sqrt_pos.mpr L
    have e : g*(((K:ℝ)+3)*√(Real.log f.R)) = ((K:ℝ)+3)/2 := by
      simp only [g]; field_simp
    have k : (7:ℝ) ≤ K := by exact_mod_cast seven
    have := mul_le_mul_of_nonneg_left root gp.le
    linarith
  unfold h0
  rw [← Real.rpow_mul (by norm_num)]
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) expo).trans (le_of_eq ?_)
  rw [Real.rpow_sub (by norm_num),Real.rpow_natCast]
  norm_num

/-- The chance that some strip of the ring is not organised at the last level
that fits. It does not depend on the noise or on the time. -/
theorem start_term {c : ℝ} (hc : 1 < c) (hf : Ready f) {N K : ℕ} (p : 0 < N)
    (h : N < W*B f.R (K+1)) :
    (N:ℝ) * Adaptive.sigma (rate c f) (K+1) ≤ (N:ℝ)^(-c) := by
  have ln := log_ring f hf p h
  have L := (rate_bounds c f hc).1
  have Nr : (0:ℝ) < N := by exact_mod_cast p
  have two : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  unfold Adaptive.sigma
  rw [Real.rpow_def_of_pos Nr]
  calc
    _ ≤ Real.exp (Real.log N) * (Real.exp 1 * Real.exp (-rate c f * (((K+1:ℕ):ℝ)+2)^2)) := by
      rw [Real.exp_log Nr]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right two (Real.exp_pos _).le) Nr.le
    _ = Real.exp (Real.log N + (1 + -rate c f * (((K+1:ℕ):ℝ)+2)^2)) := by
      rw [Real.exp_add,Real.exp_add]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      unfold rate
      push_cast
      have a := mul_le_mul_of_nonneg_left ln (show 0 ≤ (c+1)/2 by linarith)
      have k : (0:ℝ) ≤ K := by positivity
      have b : 1 ≤ ((K:ℝ)+3)^2*Real.log f.R :=
        one_le_mul_of_one_le_of_one_le (by nlinarith) L
      have d := mul_le_mul_of_nonneg_left b (show 0 ≤ (3*c+33)/2 by linarith)
      have e : -((2*c+17)*Real.log f.R)*((K:ℝ)+1+2)^2 =
        -(2*c+17)*(((K:ℝ)+3)^2*Real.log f.R) := by ring
      rw [e]
      linarith

/-- A cost fixed by the ring alone does not fit under the printed bound:
for low enough noise and a suitable time, that bound is smaller. -/
theorem uncovered {p c C δ h : ℝ} (hp : 0 < p) (hc : 0 < c) (hd : 0 < δ) (hh : 0 < h) :
    ∃ n : ℕ, 0 < n ∧ ∃ ε, 0 < ε ∧ ε ≤ δ ∧ (n:ℝ)^(-c) + C*ε + C*n*ε^h < p := by
  have a := (tendsto_rpow_neg_atTop hc).comp tendsto_natCast_atTop_atTop
  obtain ⟨n,s,pos⟩ := ((a.eventually_lt_const (show 0 < p/2 by linarith)).and
    (Filter.eventually_gt_atTop 0)).exists
  have cont : Filter.Tendsto (fun ε : ℝ => C*ε + C*n*ε^h) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have e : Filter.Tendsto (fun ε : ℝ => C*ε + C*n*ε^h) (nhds 0) (nhds (C*0 + C*n*0^h)) :=
      ((continuous_const.mul continuous_id).add (continuous_const.mul
        (Real.continuous_rpow_const hh.le))).tendsto 0
    rw [Real.zero_rpow hh.ne'] at e
    simpa using e.mono_left nhdsWithin_le_nhds
  obtain ⟨ε,l,i⟩ := ((cont.eventually_lt_const (show 0 < p/2 by linarith)).and
    (Ioc_mem_nhdsGT hd)).exists
  refine ⟨n,pos,ε,i.1,i.2,?_⟩
  simp only [Function.comp] at s
  linarith

end
end Gacs.Paper.RingEnd
#print axioms Gacs.Paper.RingEnd.stays
#print axioms Gacs.Paper.RingEnd.noise_term
#print axioms Gacs.Paper.RingEnd.start_term
#print axioms Gacs.Paper.RingEnd.uncovered
