module

public import Gacs.Paper.S07.Composition
public import Gacs.Paper.S07.FirstBudget
public import Gacs.Paper.S07.Choices
public import Gacs.Paper.S02.Rates
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The clock lemma for Theorem 7.3 (proof, pp. 73–74). A simulated period is made of k small
random waits. The chance that k waits fit in a window that is too short, or that a
long window holds only k of them, is exponentially small in k, and the bound does not
mention the slice. Both are stated as budgets, so they combine with the prices of §7. -/

@[expose] public section

namespace Gacs.Paper.Seven
open MeasureTheory ProbabilityTheory
open Gacs.Strong (Word Triple Table Path Past Runs line localRow rowLaw Row mapLaw)
open Wide (Noise upper Obeys)
open scoped ENNReal Classical
noncomputable section

variable {q : ℕ} (K : Triple q → Set (Word q)) (x : ℤ) (N m : ℕ)

/-- The cell at x makes a move of the kind K between n and n+1. -/
def tick (n : ℕ) (w : Paths q) : Prop := w (n+1) x ∈ K (localRow line w n x)

/-- Number of such moves in the first n steps that lie in the window [N,N+m). -/
def ticks (n : ℕ) (w : Paths q) : ℕ :=
  ∑ j ∈ Finset.range (min (n-N) m), if tick K x (N+j) w then 1 else 0

/-- The update dates of the window at the one site x. -/
def strip : Region := {z | z.1 = x ∧ ∃ j < m, z.2 = ((N+j:ℕ):Time)+1}

def chance (P : Table q) (r : Triple q) : ℝ := ∑ s ∈ Finset.univ.filter (· ∈ K r), P.entry r s

theorem tick_meas (n : ℕ) : MeasurableSet {w | tick K x n w} :=
  measurableSet_setOfPred.mpr ((measurable_of_finite
    (fun p : Triple q × Word q => p.2 ∈ K p.1)).comp
      ((Strong.read_local line n x).prodMk (Strong.read_point (n+1) x)))

theorem ticks_meas (n : ℕ) : Measurable (ticks K x N m n) :=
  Finset.measurable_sum _ fun j _ => Measurable.ite (tick_meas K x (N+j)) measurable_const measurable_const

variable (P : Table q)

/-- The noise of one fixed table: no room at all around it. -/
def exactly : Noise q := ⟨P,0,le_rfl⟩

theorem outlay_exact (r : Triple q) (S : Set (Word q)) :
    outlay (exactly P) r S = ENNReal.ofReal (Strong.mass P r S.toFinset) := by
  rw [outlay,exactly,add_zero,min_eq_right (Strong.mass_range _ _ _).2]

theorem chance_mass (r : Triple q) : chance K P r = Strong.mass P r (K r).toFinset := by
  rw [chance,Strong.mass]; congr 1; ext s; simp

theorem chance_range (r : Triple q) : 0 ≤ chance K P r ∧ chance K P r ≤ 1 := by
  rw [chance_mass]; exact Strong.mass_range _ _ _

/-- A factor with two values, read off one fresh letter. -/
theorem two_mean (z : ℤ → Triple q) {c θ : ℝ} (c0 : 0 ≤ c) (θ0 : 0 ≤ θ) :
    upper (exactly P) z (fun u : Draw q => ENNReal.ofReal (c * if u x ∈ K (z x) then θ else 1)) ≤
      ENNReal.ofReal (c*(1 + chance K P (z x)*(θ-1))) := by
  obtain ⟨a0,a1⟩ := chance_range K P (z x)
  have one (S : Set (Word q)) : Measurable fun u : Draw q => if u x ∈ S then (1:ℝ≥0∞) else 0 :=
    Measurable.ite ((MeasurableSet.of_discrete (s := S)).preimage (measurable_pi_apply x))
      measurable_const measurable_const
  -- a base value and one priced letter
  have key {A B : ℝ} (S : Set (Word q)) (A0 : 0 ≤ A) (B0 : 0 ≤ B) :
      upper (exactly P) z (fun u : Draw q => ENNReal.ofReal A +
        ENNReal.ofReal B * if u x ∈ S then (1:ℝ≥0∞) else 0) ≤
      ENNReal.ofReal (A + B * Strong.mass P (z x) S.toFinset) := by
    refine Wide.upper_le fun ν al => ?_
    rw [lintegral_add_left measurable_const,lintegral_const,lintegral_const_mul _ (one S),
      ENNReal.ofReal_add A0 (mul_nonneg B0 (Strong.mass_range _ _ _).1),ENNReal.ofReal_mul B0]
    refine add_le_add (mul_le_of_le_one_right' al.total) (mul_le_mul' le_rfl ?_)
    have h := (Wide.le_upper al fun u : Draw q => if u x ∈ S then (1:ℝ≥0∞) else 0).trans
      (letter_mean (exactly P) z x S)
    rwa [outlay_exact] at h
  by_cases big : 1 ≤ θ
  · have h := key (K (z x)) c0 (mul_nonneg c0 (sub_nonneg.mpr big))
    rw [← chance_mass] at h
    refine le_trans (Wide.upper_mono fun u => ?_) (h.trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring))))
    split
    · rw [mul_one,← ENNReal.ofReal_add c0 (mul_nonneg c0 (sub_nonneg.mpr big))]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
    · simp
  · have small : 0 ≤ 1-θ := by linarith [not_le.mp big]
    have h := key (K (z x))ᶜ (mul_nonneg c0 θ0) (mul_nonneg c0 small)
    have m : Strong.mass P (z x) ((K (z x))ᶜ).toFinset = 1 - chance K P (z x) := by
      rw [chance_mass,Set.toFinset_compl,eq_sub_iff_add_eq,add_comm]
      exact (Finset.sum_add_sum_compl _ _).trans (P.total _)
    have h : upper (exactly P) z (fun u : Draw q => ENNReal.ofReal (c*θ) +
        ENNReal.ofReal (c*(1-θ)) * if u x ∈ (K (z x))ᶜ then (1:ℝ≥0∞) else 0) ≤
        ENNReal.ofReal (c*θ + c*(1-θ) * (1 - chance K P (z x))) := by
      rw [← m]; convert h
    refine le_trans (Wide.upper_mono fun u => ?_) (h.trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring))))
    by_cases on : u x ∈ K (z x)
    · simp [on]
    · simp only [on,ite_false,Set.mem_compl_iff,not_false_eq_true,ite_true,mul_one]
      rw [← ENNReal.ofReal_add (mul_nonneg c0 θ0) (mul_nonneg c0 small)]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- The exponential price of a count: θ for each move, g for each step still to come. -/
def gauge (θ g : ℝ) (k : ℕ) : Process q := fun n w =>
  ENNReal.ofReal (θ^(ticks K x N m n w) * g^(m - min (n-N) m) / θ^k)

theorem tick_replace (n : ℕ) (w : Paths q) (u : Draw q) :
    tick K x n (replace n w u) ↔ u x ∈ K (localRow line w n x) := by
  have e : localRow line (replace n w u) n x = localRow line w n x := by
    simp only [localRow,old w u le_rfl]
  rw [tick,e,new]

theorem tick_congr {n : ℕ} {w v : Paths q} (e : w n = v n) (e' : w (n+1) x = v (n+1) x) :
    tick K x n w ↔ tick K x n v := by simp only [tick,localRow,e,e']

theorem ticks_known (n : ℕ) (w v : Paths q) (h : ∀ j ≤ n, w j = v j) :
    ticks K x N m n w = ticks K x N m n v := by
  refine Finset.sum_congr rfl fun j hj => ?_
  have l : N+j < n := by have := Finset.mem_range.mp hj; omega
  exact if_congr (tick_congr K x (h _ l.le) (congrFun (h _ l) x)) rfl rfl

theorem gauge_budget {θ g : ℝ} (θ0 : 0 < θ) (g0 : 0 ≤ g) (k : ℕ)
    (rate : ∀ r, 1 + chance K P r*(θ-1) ≤ g) :
    Budget (exactly P) (strip x N m) (ENNReal.ofReal (g^m/θ^k)) (gauge K x N m θ g k) := by
  refine ⟨fun n => (measurable_of_countable (fun c : ℕ =>
    ENNReal.ofReal (θ^c * g^(m - min (n-N) m) / θ^k))).comp (ticks_meas K x N m n),
    fun w => by simp [gauge,ticks],?_,?_⟩
  · intro n w v rows site
    have e : ticks K x N m (n+1) w = ticks K x N m (n+1) v := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj := Finset.mem_range.mp hj
      have l : N+j ≤ n := by omega
      have c : w (N+j+1) x = v (N+j+1) x := by
        rcases l.lt_or_eq with l | l
        · rw [rows (N+j+1) l]
        · rw [l]; exact site x ⟨rfl,j,by omega,by rw [l]⟩
      exact if_congr (tick_congr K x (rows _ l) c) rfl rfl
    simp only [gauge,e]
  · intro n w
    have past (u : Draw q) : ticks K x N m n (replace n w u) = ticks K x N m n w :=
      ticks_known K x N m n _ _ fun j hj => old w u hj
    by_cases on : N ≤ n ∧ n < N+m
    · have a : min (n+1-N) m = (n-N)+1 := by omega
      have b : min (n-N) m = n-N := by omega
      let c := θ^(ticks K x N m n w) * g^(m-(n-N+1)) / θ^k
      have c0 : 0 ≤ c := by positivity
      have e (u : Draw q) : gauge K x N m θ g k (n+1) (replace n w u) = ENNReal.ofReal (c *
          if u x ∈ K (localRow line w n x) then θ else 1) := by
        have s : ticks K x N m (n+1) (replace n w u) = ticks K x N m n w +
            if u x ∈ K (localRow line w n x) then 1 else 0 := by
          rw [← past u]
          simp only [ticks,a,b,Finset.sum_range_succ,show N+(n-N) = n by omega,tick_replace]
        simp only [gauge,s,a,c]
        congr 1
        split <;> simp only [pow_add,pow_one,pow_zero] <;> ring
      simp only [e]
      refine (two_mean K x P (localRow line w n) c0 θ0.le).trans ?_
      refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (rate _) c0).trans (le_of_eq ?_))
      simp only [c,b]
      rw [show m-(n-N) = m-(n-N+1)+1 by omega,pow_succ]; ring
    · have a : min (n+1-N) m = min (n-N) m := by omega
      have e (u : Draw q) : gauge K x N m θ g k (n+1) (replace n w u) = gauge K x N m θ g k n w := by
        have s : ticks K x N m (n+1) (replace n w u) = ticks K x N m n w := by
          rw [← past u]; simp only [ticks,a]
        simp only [gauge,s,a]
      simp only [e,Wide.upper_const,le_refl]

/-- A price may always be rounded up. -/
theorem covers_le (P : Noise q) {V : Region} {D : Set (Paths q)} {b c : ℝ≥0∞} (h : covers P V D b) (l : b ≤ c) :
    covers P V D c := by
  obtain ⟨F,B,n,p⟩ := h
  have B' := combine B (constant_budget P V (c-b))
  rw [add_tsub_cancel_of_le l,Set.union_self] at B'
  exact ⟨_,B',n,fun i hi w hw => (p i hi w hw).trans le_self_add⟩

/-- Both tails at once. -/
theorem count_price {θ g : ℝ} (θ0 : 0 < θ) (g0 : 0 ≤ g) (k : ℕ)
    (rate : ∀ r, 1 + chance K P r*(θ-1) ≤ g) {D : Set (Paths q)}
    (far : ∀ w ∈ D, θ^k ≤ θ^(ticks K x N m (N+m) w)) :
    covers (exactly P) (strip x N m) D (ENNReal.ofReal (g^m/θ^k)) := by
  refine ⟨_,gauge_budget K x N m P θ0 g0 k rate,N+m,fun n hn w hw => ?_⟩
  have e : ticks K x N m n w = ticks K x N m (N+m) w := by
    simp only [ticks,show min (n-N) m = m by omega,show min (N+m-N) m = m by omega]
  simp only [gauge,e,show min (n-N) m = m by omega,Nat.sub_self,pow_zero,mul_one]
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal ((one_le_div (by positivity)).mpr (far w hw))

/-- A clock that runs too fast: k moves in a window whose expected number is at most
(1-κ)k cost exp(-kκ²/2). -/
theorem fast {p κ : ℝ} (κ0 : 0 ≤ κ) (k : ℕ) (up : ∀ r, chance K P r ≤ p)
    (short : m*p ≤ (1-κ)*k) :
    covers (exactly P) (strip x N m) {w | k ≤ ticks K x N m (N+m) w} (ENNReal.ofReal (Real.exp (-(k*κ^2/2)))) := by
  have p0 : 0 ≤ p := (Finset.sum_nonneg fun s _ => (P.range default s).1).trans (up default)
  have θ0 : 0 < 1+κ := by linarith
  refine covers_le _ (count_price K x N m P θ0 (g := 1+p*κ) (by positivity) k (fun r => ?_)
    (fun w hw => pow_le_pow_right₀ (by linarith) hw)) (ENNReal.ofReal_le_ofReal ?_)
  · have := mul_le_mul_of_nonneg_right (up r) κ0
    linarith
  have a : (1+p*κ)^m ≤ Real.exp (m*(p*κ)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) m
  have log : κ - κ^2/2 ≤ Real.log (1+κ) := by
    refine le_trans ?_ (Real.le_log_one_add_of_nonneg κ0)
    rw [le_div_iff₀ (by linarith)]
    nlinarith [pow_nonneg κ0 3]
  have b : Real.exp (k*(κ-κ^2/2)) ≤ (1+κ)^k := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le ((Real.le_log_iff_exp_le θ0).mp log) k
  rw [div_le_iff₀ (by positivity)]
  refine a.trans (le_trans ?_ (mul_le_mul_of_nonneg_left b (Real.exp_pos _).le))
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have := mul_le_mul_of_nonneg_right short κ0
  nlinarith

/-- A clock that runs too slow: at most k moves in a window whose expected number is at
least (1+κ)k cost exp(-kκ²/6). -/
theorem slow {p κ : ℝ} (κ0 : 0 ≤ κ) (κ1 : κ ≤ 1) (p1 : p ≤ 1) (k : ℕ) (low : ∀ r, p ≤ chance K P r)
    (long : (1+κ)*k ≤ m*p) :
    covers (exactly P) (strip x N m) {w | ticks K x N m (N+m) w ≤ k} (ENNReal.ofReal (Real.exp (-(k*κ^2/6)))) := by
  let y := κ/4
  have y0 : 0 ≤ y := by positivity
  have y1 : y ≤ 1/4 := by simp only [y]; linarith
  have θ0 : 0 < 1-y := by linarith
  have g0 : 0 ≤ 1-p*y := by nlinarith
  refine covers_le _ (count_price K x N m P θ0 g0 k (fun r => ?_)
    (fun w hw => pow_le_pow_of_le_one θ0.le (by linarith) hw)) (ENNReal.ofReal_le_ofReal ?_)
  · have := mul_le_mul_of_nonneg_right (low r) y0
    linarith
  have a : (1-p*y)^m ≤ Real.exp (m*(-(p*y))) := by
    rw [Real.exp_nat_mul]
    refine pow_le_pow_left₀ g0 ?_ m
    have := Real.add_one_le_exp (-(p*y)); linarith
  have log : -(y + 4/3*y^2) ≤ Real.log (1-y) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos θ0)
    have : (1-y)⁻¹ ≤ 1 + y + 4/3*y^2 := by
      rw [inv_le_iff_one_le_mul₀ θ0]
      nlinarith [mul_nonneg (mul_nonneg y0 y0) (sub_nonneg.mpr y1)]
    linarith
  have b : Real.exp (k*(-(y+4/3*y^2))) ≤ (1-y)^k := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le ((Real.le_log_iff_exp_le θ0).mp log) k
  rw [div_le_iff₀ (by positivity)]
  refine a.trans (le_trans ?_ (mul_le_mul_of_nonneg_left b (Real.exp_pos _).le))
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have := mul_le_mul_of_nonneg_right long y0
  have k0 : (0:ℝ) ≤ k := k.cast_nonneg
  simp only [y] at this ⊢
  nlinarith

/-- Total rate of the moves of kind K. -/
def speed (R : Rates q) (r : Triple q) : ℝ := ∑ s ∈ Finset.univ.filter (· ∈ K r), R.entry r s

theorem chance_slice (R : Rates q) {δ : ℝ} (h : smallStep R δ) (real : ∀ r, r.2.1 ∉ K r) (r : Triple q) :
    chance K (discretize R h) r = δ * speed K R r := by
  rw [chance,speed,Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have ne : s ≠ r.2.1 := fun e => real r (e ▸ (Finset.mem_filter.mp hs).2)
  simp [discretize,approximant,ne]

/-- A perturbation below ε changes the speed by at most ε for each letter. -/
theorem speed_near {R R' : Rates q} {ε : ℝ} (h : nearRates R R' ε) (r : Triple q) :
    |speed K R' r - speed K R r| ≤ Fintype.card (Word q) * ε := by
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans (h default default).le
  rw [speed,speed,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun s _ => (h r s).le).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) ε0

variable {K}

/-- Clock lemma, too fast. The bound is the same for every slice δ: only the length
mδ of the window counts. -/
theorem clock_fast (R : Rates q) (real : ∀ r, r.2.1 ∉ K r) {δ v L κ : ℝ} (h : smallStep R δ)
    (κ0 : 0 ≤ κ) (k : ℕ) (v0 : 0 ≤ v) (up : ∀ r, speed K R r ≤ v) (len : m*δ ≤ L)
    (short : L*v ≤ (1-κ)*k) :
    covers (exactly (discretize R h)) (strip x N m) {w | k ≤ ticks K x N m (N+m) w}
      (ENNReal.ofReal (Real.exp (-(k*κ^2/2)))) := by
  refine fast K x N m _ (p := δ*v) κ0 k (fun r => ?_) ?_
  · rw [chance_slice K R h real r]
    exact mul_le_mul_of_nonneg_left (up r) h.1.le
  · rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right len v0).trans short

/-- Clock lemma, too slow. -/
theorem clock_slow (R : Rates q) (real : ∀ r, r.2.1 ∉ K r) {δ v L κ : ℝ} (h : smallStep R δ)
    (κ0 : 0 ≤ κ) (κ1 : κ ≤ 1) (k : ℕ) (v0 : 0 ≤ v) (low : ∀ r, v ≤ speed K R r) (len : L ≤ m*δ)
    (long : (1+κ)*k ≤ L*v) :
    covers (exactly (discretize R h)) (strip x N m) {w | ticks K x N m (N+m) w ≤ k}
      (ENNReal.ofReal (Real.exp (-(k*κ^2/6)))) := by
  have lo (r : Triple q) : δ*v ≤ chance K (discretize R h) r := by
    rw [chance_slice K R h real r]
    exact mul_le_mul_of_nonneg_left (low r) h.1.le
  refine slow K x N m _ (p := δ*v) κ0 κ1 ?_ k lo ?_
  · exact (lo default).trans (chance_range K _ default).2
  · rw [← mul_assoc]
    exact long.trans (mul_le_mul_of_nonneg_right len v0)

/-- In the paper's shape: the rate is k (there k = 3n) up to a relative error κ/2, which
leaves room for the perturbation. A window of length 1-2κ rarely holds k moves. -/
theorem period_short (R : Rates q) (real : ∀ r, r.2.1 ∉ K r) {δ κ : ℝ} (h : smallStep R δ)
    (κ0 : 0 ≤ κ) (_ : κ ≤ 1/2) (k : ℕ) (up : ∀ r, speed K R r ≤ k*(1+κ/2)) (len : m*δ ≤ 1-2*κ) :
    covers (exactly (discretize R h)) (strip x N m) {w | k ≤ ticks K x N m (N+m) w}
      (ENNReal.ofReal (Real.exp (-(k*κ^2/2)))) := by
  have k0 : (0:ℝ) ≤ k := k.cast_nonneg
  refine clock_fast x N m R real h κ0 k (by positivity) up len ?_
  have : (1-2*κ)*(1+κ/2) ≤ 1-κ := by nlinarith [sq_nonneg κ]
  nlinarith [mul_le_mul_of_nonneg_left this k0]

/-- A window of length 1+2κ rarely holds k moves or fewer. -/
theorem period_long (R : Rates q) (real : ∀ r, r.2.1 ∉ K r) {δ κ : ℝ} (h : smallStep R δ)
    (κ0 : 0 ≤ κ) (κ1 : κ ≤ 1/2) (k : ℕ) (low : ∀ r, k*(1-κ/2) ≤ speed K R r) (len : 1+2*κ ≤ m*δ) :
    covers (exactly (discretize R h)) (strip x N m) {w | ticks K x N m (N+m) w ≤ k}
      (ENNReal.ofReal (Real.exp (-(k*κ^2/6)))) := by
  have k0 : (0:ℝ) ≤ k := k.cast_nonneg
  refine clock_slow x N m R real h κ0 (by linarith) k (mul_nonneg k0 (by linarith)) low len ?_
  have : 1+κ ≤ (1+2*κ)*(1-κ/2) := by nlinarith [mul_nonneg κ0 (sub_nonneg.mpr κ1)]
  nlinarith [mul_le_mul_of_nonneg_left this k0]

end
end Gacs.Paper.Seven
#print axioms Gacs.Paper.Seven.period_short
#print axioms Gacs.Paper.Seven.period_long
#print axioms Gacs.Paper.Seven.clock_fast
#print axioms Gacs.Paper.Seven.clock_slow
#print axioms Gacs.Paper.Seven.speed_near
