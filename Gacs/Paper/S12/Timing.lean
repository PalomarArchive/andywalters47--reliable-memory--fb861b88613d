module

public import Gacs.Paper.S12.Footprint
public import Gacs.Paper.S11.Integral

/-! D12.10 and (12.2)–(12.9), using the upper ratio
3/2 for the discrete application. The correction of Δ
is recorded on #4063–4064. -/

@[expose] public section

namespace Gacs.Paper.Twelve

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

open Eleven (Layout U upper lower P B Q)

def p₀ := 22
/-- Lookback of a contact (span₀+2 upper periods): two five-period births and one creating delay. -/
def span₀ := 26
def p₁ := 6 * p₀
/-- The marker timer. The shared `p₁` stays with death, passive and march. -/
def coolTime := 128
def p₂ := 3 * healSpan * p₀
def p₃ := 11 * p₂ / 2

def tau (p : ℕ) (T : Time) := (p+1:Time) * T

/-- The common upper ratio 3/2 gives the displayed
relations (12.7)–(12.9), with p₀ enlarged enough for the
strict Δ < p₀ on p.148 as well as p₀ ≥ 5λ. -/
theorem constants :
    delta < p₀ ∧ 5*(3:ℚ)/2 ≤ p₀ ∧
    (p₁:ℚ) = 4*(3/2)*p₀ ∧ (p₂:ℚ) = 2*healSpan*(3/2)*p₀ ∧
    (p₃:ℚ) = (3*(3/2)+1)*p₂ ∧
    p₀ < p₁ ∧ p₁ < p₂ ∧ p₂ < p₃ ∧
    p₁ = 132 ∧ p₂ = 2838 ∧ p₃ = 15609 := by
  norm_num [p₀,p₁,p₂,p₃,healSpan,delta]

structure Level where
  plan : Layout
  n : ℕ

def Level.next (s : Level) : Level := ⟨s.plan,s.n+1⟩

variable (s : Level)

def Level.B := Eleven.B s.plan.R s.n
def Level.Q := Eleven.Q s.plan.R s.n
def Level.P := Eleven.P s.plan.R s.n
def Level.low : Time := lower s.plan.R s.n
def Level.high : Time := upper s.plan.R s.n
def Level.compute := s.plan.K * s.plan.R * s.next.P * s.Q
def Level.process := s.compute + s.plan.K * s.plan.R * s.next.P * s.Q
def Level.growing := s.process + s.plan.R * s.next.P * s.Q
def Level.stop := s.growing + 9*s.Q
def Level.U := s.stop + 4*s.Q

/-- The physical step has size B*=QB and positive
time limits complying with (11.2). -/
theorem limits : s.next.B = s.Q * s.B ∧ 0 < s.B ∧
    0 < s.low ∧ s.low ≤ s.high ∧ 2*s.high ≤ 3*s.low := by
  obtain ⟨b,t,_⟩ := Eleven.scales_pos s.plan.large s.n
  have l : 2 * upper s.plan.R s.n ≤ 3 * lower s.plan.R s.n := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < s.n+1)
    have d := Eleven.ratio s.plan.large s.n
    convert d.trans (Nat.mul_le_mul_right (lower s.plan.R s.n)
      (show 3*s.n+2 ≤ 3*(s.n+1) by omega)) using 1 <;> ring
  refine ⟨?_,b,?_,?_,?_⟩
  · exact Nat.mul_comm _ _
  · unfold Level.low
    exact_mod_cast t
  · unfold Level.low Level.high
    exact_mod_cast Eleven.ordered s.plan.large s.n
  · unfold Level.low Level.high
    exact_mod_cast l

/-- The colony size is even so the central address Q/2
in the germ rules is exact. R is a multiple of ten for
the one-tenth phase lengths. -/
theorem divisions : 2 ∣ s.Q ∧ 10 ∣ s.plan.R ∧ 42 ∣ s.Q := by
  have d : 210 ∣ s.plan.R := dvd_trans (dvd_mul_right _ _) s.plan.aligned
  have h : 210 ∣ s.Q := d.trans (dvd_pow_self _ (by omega : s.n+2 ≠ 0))
  exact ⟨dvd_trans (by decide : 2 ∣ 210) h,dvd_trans (by decide : 10 ∣ 210) d,
    dvd_trans (by decide : 42 ∣ 210) h⟩

/-- Every level has at least 210 cells and positive
durations for every explicitly scheduled interval. -/
theorem stages : 210 ≤ s.Q ∧ 0 < s.compute ∧ s.compute < s.process ∧
    s.process < s.growing ∧ s.growing < s.stop ∧ s.stop < s.U-1 := by
  obtain ⟨_,r,p,q,_⟩ := Eleven.lengths s.plan s.n
  have k := s.plan.positive
  have c : 210 ≤ s.Q := Nat.le_of_dvd q
    ((dvd_trans (dvd_mul_right _ _) s.plan.aligned).trans
      (dvd_pow_self _ (by omega : s.n+2 ≠ 0)))
  have j : 0 < s.next.P := (Eleven.lengths s.plan (s.n+1)).2.2.1
  have l : 0 < s.Q := q
  have e : 0 < s.plan.R * s.next.P * s.Q := by positivity
  have b : 0 < s.compute := by unfold Level.compute; positivity
  refine ⟨c,b,?_,?_,?_,?_⟩
  · exact Nat.lt_add_of_pos_right b
  · exact Nat.lt_add_of_pos_right e
  · unfold Level.stop; omega
  · unfold Level.U; omega

/-- The exact stage lengths entail the identity
U′=p₁U charged in the preceding section. -/
theorem elapsed : U s.plan.R s.n = p₁*s.U := by
  rw [Eleven.charge]
  change 132 * (((2*s.plan.K+1)*s.plan.R*s.next.P + 9 + 4)*s.Q) = 132 * s.U
  unfold Level.U Level.stop Level.growing Level.process Level.compute
  ring

end
end Gacs.Paper.Twelve
