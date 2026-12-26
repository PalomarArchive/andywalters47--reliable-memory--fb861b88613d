module

public import Cont32.Cause

/-! The price of a flag. The rates of the clock cell, the slices of a rate matrix near them,
and the sum over the causes. A period is divided in M parts of g rows; only windows that
start at such a part are tested, so their number depends on M alone and not on the slice. -/

@[expose] public section

namespace Cont32
open MeasureTheory Gacs.Paper
open Gacs.Strong (Word Triple Table line localRow)
open Seven (Paths MarkedRule timeMark Det Rand attach tick ticks speed chance covers region Region outlay exactly strip)
open scoped Classical ENNReal
noncomputable section
namespace Machine
variable {m : ℕ} {q : ℕ} {Tr : MarkedRule q}

variable (m Tr) in
/-- Theorem 7.3's rate matrix: the hand moves at rate 2^m, and each coin has half of it. -/
def rates (big : 1 ≤ m) : Rates (bits m q) where
  entry r s := ∑ j : Bool, if s = move m Tr r j then (2^m/2 : ℝ) else 0
  nonneg r s := Finset.sum_nonneg fun j _ => by split <;> positivity
  diagonal r := Finset.sum_eq_zero fun j _ => ite_eq_right fun e => moves_real big r ⟨j,e⟩

variable {big : 1 ≤ m}

theorem speed_moves (r : Triple (bits m q)) : speed (moves m Tr) (rates m Tr big) r = 2^m := by
  rw [speed]
  simp only [rates]
  rw [Finset.sum_comm]
  have e (j : Bool) : ∑ s ∈ Finset.univ.filter (· ∈ moves m Tr r), (if s = move m Tr r j then (2^m/2 : ℝ) else 0) = 2^m/2 := by
    rw [Finset.sum_ite_eq' _ (move m Tr r j)]
    exact ite_eq_left (Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,rfl⟩)
  simp only [e,Fintype.sum_bool]; ring

/-- What the automaton cannot do in one step. -/
def broken (r : Triple (bits m q)) : Set (Word (bits m q)) := {s | s ≠ r.2.1 ∧ s ∉ moves m Tr r}

theorem speed_broken (r : Triple (bits m q)) : speed (broken (Tr := Tr)) (rates m Tr big) r = 0 := by
  refine Finset.sum_eq_zero fun s hs => ?_
  change ∑ j : Bool, (if s = move m Tr r j then (2^m/2 : ℝ) else 0) = 0
  refine Finset.sum_eq_zero fun j _ => ite_eq_right fun e => ?_
  exact (Finset.mem_filter.mp hs).2.2 ⟨j,e⟩

/-- The slice conditions: M parts of g rows make at most one unit of time, and nearly one. -/
structure Slice (M g : ℕ) (δ : ℝ) : Prop where
  big : 16000004 ≤ M
  parts : 0 < g
  short : M*g*δ ≤ 1
  long : 1-1/(2*M) ≤ M*g*δ

variable {M g : ℕ} {δ e : ℝ} {R : Rates (bits m q)}

/-- The perturbation, summed over the letters. -/
def spread (m q : ℕ) (e : ℝ) : ℝ := Fintype.card (Word (bits m q)) * e

structure Near (Tr : MarkedRule q) (big : 1 ≤ m) (R : Rates (bits m q)) (M : ℕ) (e : ℝ) : Prop where
  close : nearRates (rates m Tr big) R e
  small : spread m q e ≤ 1/(2*M)

variable (h : smallStep R δ) (s : Slice M g δ) (nr : Near Tr big R M e) (x : ℤ)

include nr in
theorem spread_nonneg : 0 ≤ spread m q e :=
  mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans (nr.close default default).le)

include nr in
theorem speed_bounds (r : Triple (bits m q)) : |speed (moves m Tr) R r - 2^m| ≤ spread m q e := by
  have := Seven.speed_near (moves m Tr) nr.close r
  rwa [speed_moves] at this

include nr s in
theorem speed_range (r : Triple (bits m q)) : ((2^m:ℕ):ℝ)*(1-(1/(M:ℝ))/2) ≤ speed (moves m Tr) R r ∧
    speed (moves m Tr) R r ≤ ((2^m:ℕ):ℝ)*(1+(1/(M:ℝ))/2) := by
  have a := abs_le.mp (speed_bounds nr r)
  have b := nr.small
  have M0 : (0:ℝ) < M := by exact_mod_cast (show 0 < M by have := s.big; omega)
  have c : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
  have d : 1/(2*(M:ℝ)) ≤ 2^m*((1/(M:ℝ))/2) := by
    rw [show 1/(2*(M:ℝ)) = (1/(M:ℝ))/2 by field_simp]
    exact le_mul_of_one_le_left (by positivity) c
  push_cast
  constructor <;> nlinarith [a.1,a.2]

include nr in
theorem broken_price (r : Triple (bits m q)) :
    chance (broken (Tr := Tr)) (discretize R h) r ≤ δ*spread m q e := by
  rw [Seven.chance_slice (broken (Tr := Tr)) R h (fun r (a : r.2.1 ≠ r.2.1 ∧ _) => a.1 rfl)]
  have := Seven.speed_near (broken (Tr := Tr)) nr.close r
  rw [speed_broken,sub_zero] at this
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans this) h.1.le

include nr in
/-- One step which the automaton does not have. -/
theorem illegal_paid (n : ℕ) : covers (exactly (discretize R h)) {z | z = (x,(n:Time)+1)}
    {w | ¬legal m Tr w x n} (ENNReal.ofReal (δ*spread m q e)) := by
  let V : Seven.Rectangle := ⟨x,x+1,n,n+1⟩
  have i : Seven.inside V n := ⟨⟨le_rfl,lt_add_one _⟩,lt_add_one _,le_rfl⟩
  have q1 : covers (exactly (discretize R h)) (region V) {w | Seven.enters V (broken (Tr := Tr)) n w}
      (ENNReal.ofReal (δ*spread m q e)) := by
    refine Seven.single_update i _ fun r => ?_
    rw [Seven.outlay_exact]
    refine ENNReal.ofReal_le_ofReal ?_
    have c := broken_price (Tr := Tr) (big := big) h nr r
    rwa [Seven.chance_mass] at c
  obtain ⟨F,B,N,pay⟩ := q1
  refine ⟨F,⟨B.meas,B.initial,fun n' w v old new => ?_,B.step⟩,N,fun k hk w hw => pay k hk w ?_⟩
  · refine B.support n' w v old fun y hy => new y ?_
    obtain ⟨⟨a,b⟩,c,d⟩ := hy
    have ey : y = x := by change x ≤ y at a; change y < x+1 at b; omega
    have en : n' = n := by
      change (n:Time) < n'+1 at c; change (n':Time)+1 ≤ n+1 at d
      have c : n < n'+1 := by exact_mod_cast c
      have d : n'+1 ≤ n+1 := by exact_mod_cast d
      omega
    change (y,(n':Time)+1) = (x,(n:Time)+1)
    rw [ey,en]
  · have hw : ¬legal m Tr w x n := hw
    rw [legal,not_or] at hw
    refine ⟨?_,hw.2⟩
    change w (n+1) x ≠ (localRow line w n x).2.1
    rw [center]; exact hw.1

include nr s h in
/-- Too many moves in a window of M-3 parts. -/
theorem fast_paid (a : ℕ) : covers (exactly (discretize R h)) (strip x a ((M-3)*g))
    {w | 2^m ≤ count m Tr w x a (a+(M-3)*g)} (ENNReal.ofReal (Real.exp (-(((2^m:ℕ):ℝ)*(1/(M:ℝ))^2/2)))) := by
  have M1 : 16000004 ≤ (M:ℝ) := by exact_mod_cast s.big
  have M0 : (0:ℝ) < M := by linarith
  refine Seven.monotone (Seven.period_short (K := moves m Tr) x a ((M-3)*g) R (moves_real big) (κ := 1/(M:ℝ)) h (by positivity)
    ?_ (2^m) (fun r => (speed_range s nr r).2) ?_) Set.Subset.rfl (fun w hw => ?_) le_rfl
  · rw [div_le_div_iff₀ M0 (by norm_num)]; linarith
  · have c : (((M-3)*g:ℕ):ℝ) = (M-3)*g := by rw [Nat.cast_mul,Nat.cast_sub (by have := s.big; omega)]; norm_num
    rw [c]
    have sh := s.short
    have e1 : ((M:ℝ)-3)*g*δ = (1-3/M)*(M*g*δ) := by field_simp
    rw [e1]
    have t : 0 ≤ 1-3/(M:ℝ) := by rw [sub_nonneg,div_le_one M0]; linarith
    calc _ ≤ (1-3/(M:ℝ))*1 := mul_le_mul_of_nonneg_left sh t
      _ ≤ _ := by have : 0 < 1/(M:ℝ) := by positivity
                  have : 3/(M:ℝ) = 3*(1/M) := by ring
                  linarith
  · change 2^m ≤ ticks _ _ _ _ _ _
    rw [count_ticks]; exact hw

include nr s h in
/-- Too few moves in a window of M+3 parts. -/
theorem slow_paid (a : ℕ) : covers (exactly (discretize R h)) (strip x a ((M+3)*g))
    {w | count m Tr w x a (a+(M+3)*g) < 2^m} (ENNReal.ofReal (Real.exp (-(((2^m:ℕ):ℝ)*(1/(M:ℝ))^2/6)))) := by
  have M1 : 16000004 ≤ (M:ℝ) := by exact_mod_cast s.big
  have M0 : (0:ℝ) < M := by linarith
  refine Seven.monotone (Seven.period_long (K := moves m Tr) x a ((M+3)*g) R (moves_real big) (κ := 1/(M:ℝ)) h (by positivity)
    ?_ (2^m) (fun r => (speed_range s nr r).1) ?_) Set.Subset.rfl (fun w hw => ?_) le_rfl
  · rw [div_le_div_iff₀ M0 (by norm_num)]; linarith
  · push_cast
    have lo := s.long
    have e1 : ((M:ℝ)+3)*g*δ = (1+3/M)*(M*g*δ) := by field_simp
    rw [e1]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (by positivity))
    have u : 0 < 1/(M:ℝ) := by positivity
    have v : 1/(M:ℝ) ≤ 1/16000004 := one_div_le_one_div_of_le (by norm_num) M1
    rw [show 3/(M:ℝ) = 3*(1/M) by ring,show 1/(2*(M:ℝ)) = (1/M)/2 by field_simp]
    nlinarith
  · change ticks _ _ _ _ _ _ ≤ 2^m
    rw [count_ticks]; exact le_of_lt hw

include nr s h in
/-- No move at all in one part. -/
theorem idle_paid (a : ℕ) : covers (exactly (discretize R h)) (strip x a g)
    {w | count m Tr w x a (a+g) = 0} (ENNReal.ofReal (Real.exp (-(((2^m/(8*M):ℕ):ℝ)*1^2/6)))) := by
  have M1 : 16000004 ≤ (M:ℝ) := by exact_mod_cast s.big
  have M0 : (0:ℝ) < M := by linarith
  have v : 1/(M:ℝ) ≤ 1 := by rw [div_le_one M0]; linarith
  have v0 : 0 < 1/(M:ℝ) := by positivity
  refine Seven.monotone (Seven.clock_slow (K := moves m Tr) x a g R (moves_real big) (v := 2^m/2) (L := 1/(2*M)) (κ := 1) h
    (by norm_num) le_rfl (2^m/(8*M)) (by positivity) (fun r => ?_) ?_ ?_) Set.Subset.rfl (fun w hw => ?_) le_rfl
  · refine le_trans ?_ (speed_range s nr r).1
    push_cast
    have : (0:ℝ) < 2^m := by positivity
    nlinarith
  · have lo := s.long
    rw [div_le_iff₀ (by positivity)]
    have e1 : (g:ℝ)*δ*(2*M) = 2*(M*g*δ) := by ring
    rw [e1]
    have : 1/(2*(M:ℝ)) = (1/M)/2 := by field_simp
    linarith
  · have d : ((2^m/(8*M):ℕ):ℝ) ≤ 2^m/(8*M) := by
      have := @Nat.cast_div_le ℝ _ _ _ (2^m) (8*M)
      push_cast at this ⊢
      exact this
    calc (1+1)*((2^m/(8*M):ℕ):ℝ) ≤ 2*(2^m/(8*M)) := by linarith
      _ = _ := by field_simp; ring
  · change ticks _ _ _ _ _ _ ≤ _
    rw [count_ticks]
    exact (show count m Tr w x a (a+g) = 0 from hw).le.trans (Nat.zero_le _)

end Machine
end
end Cont32
