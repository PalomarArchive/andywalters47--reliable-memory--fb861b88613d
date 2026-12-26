module

public import Gacs.Paper.S17.Observation
public import Gacs.Paper.Frontier.Dye

/-! 17.2 → 19.5. Reuse the single candidate history through the displacement test, including the pre-Purge observations. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ}
namespace Window
variable (z : Window p d)

open Fourteen

def look := z.k.island+5698*z.j.M.P.upper

/-- The two extra upper periods permit retrospective checks
of the physical hold immediately before a decoded switch. -/
theorem warmed : z.a = z.look+2*z.j.M.P.upper := by
  change z.k.island+5700*z.j.M.P.upper = _
  unfold look
  ring

/-- The protection radius and split interval of the selected
candidate pay for the whole active working strip. This charge
does not require any guard after the selected date. -/
theorem clean_band (g : z.recoveryPast) :
    Gap15.clearArea z.j.A (z.e.left-2*z.j.M.B)
      (z.e.left+((z.j.s.Q:ℤ)+2)*z.j.M.B) z.look z.readyBy := by
  intro y w low high late stop
  apply g
  · have width : 210*(z.j.M.B:ℤ) ≤ (z.j.s.Q:ℤ)*z.j.M.B :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (stages z.j.s).1) (by positivity)
    change 10*(z.e.left-2*z.j.M.B)-31*z.j.M.B ≤ 10*y at low
    change 10*y < 10*(z.e.left+((z.j.s.Q:ℤ)+2)*z.j.M.B)+41*z.j.M.B at high
    change Nineteen.tested z.j.s z.e.left y
    unfold Nineteen.tested
    change 10*(z.e.left-2*(z.j.s.B:ℤ))-31*z.j.s.B ≤ 10*y at low
    change 10*y < 10*(z.e.left+((z.j.s.Q:ℤ)+2)*z.j.s.B)+41*z.j.s.B at high
    change 210*(z.j.s.B:ℤ) ≤ (z.j.s.Q:ℤ)*z.j.s.B at width
    ring_nf at low high ⊢
    constructor <;> linarith only [low,high,width,show (0:ℤ) ≤ z.j.s.B by positivity]
  · exact stop.trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (by norm_num : (3:Time) ≤ 160) zero_le) _)
  have span (h : Time) : 100005*h ≤ Fifteen.splitT Fifteen.paidIsland h := by
    have c : Fifteen.splitN Fifteen.paidIsland = 19668 := by decide
    have r : p₂ = 2838 := rfl
    rw [Fifteen.splitT,tau,c,r,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have c : z.k.island < w+5*z.j.M.P.upper := le_self_add.trans_lt late
  exact (z.end_limit.trans_lt (add_lt_add_left c _)).trans_le (by
    rw [add_assoc,←add_mul,show (5:Time)+100000=100005 by norm_num]
    exact (add_le_add_right (span _) _).trans le_self_add)

/-- At an address, the nearest neighbors, and the whole two-body
fringe, both guard and existence tests follow without a separate
warming premise. -/
theorem inspected (g : z.recoveryPast) {i : ℕ} (k : i < z.j.s.Q)
    {y : ℤ} (loc : |y-Seventeen.baseAt z.j.A z.e.left i| ≤ 2*(z.j.M.B:ℤ))
    {v : Time} (l : z.a < v+3*z.j.M.P.upper) (e : v ≤ z.readyBy) :
    Fifteen.tested z.j.A ⟨y,v⟩ ∧ guard z.j.M z.j.h y v true := by
  have early : z.look < v+z.j.M.P.upper := by
    rw [z.warmed] at l
    exact lt_of_add_lt_add_right (l.trans_eq (by
      show v+3*z.j.M.P.upper = v+z.j.M.P.upper + 2*z.j.M.P.upper
      ring))
  have warm : 2*z.j.M.P.upper ≤ z.look :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 5698) zero_le) le_add_self
  apply (z.clean_band g).testedAt warm _ early e
  have h := abs_le.mp loc
  have a : (0:ℤ) ≤ (i:ℤ)*z.j.M.B := by positivity
  have b : (i:ℤ)*z.j.M.B ≤ (z.j.s.Q:ℤ)*z.j.M.B :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast k.le) (by positivity)
  change -(2*(z.j.M.B:ℤ)) ≤ y-(z.e.left+(i:ℤ)*z.j.M.B) ∧
    y-(z.e.left+(i:ℤ)*z.j.M.B) ≤ 2*z.j.M.B at h
  rw [add_mul]
  exact ⟨by omega,by omega⟩

/-- The full observations used by the entrance and grant proofs
need only run through the settlement date. -/
theorem warm_column (g : z.recoveryPast) {i : ℕ} (k : i < z.j.s.Q) :
    FrontTests z.j.A (Seventeen.baseAt z.j.A z.e.left i) z.a z.readyBy := by
  have early : 3*z.j.M.P.upper ≤ z.a :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 5700) zero_le) le_add_self
  refine ⟨early,?_⟩
  rintro y (rfl|⟨j,rfl⟩) v l e
  · exact z.inspected g k (by simp) l e
  exact z.inspected g k (by cases j <;> simp [Gap15.near,Ten.shift,show z.j.A.M.B = z.j.M.B by rfl] <;> omega) l e

/-- Each genuine requested target receives the same complete §10
aperture. The issuing condition follows from the visible bid test
in the actual lower process. -/
theorem trial_zone (g : z.recoveryPast) {i : ℕ} (k : i < z.r.length)
    {v : Time} (l : z.a ≤ v) (e : stepEnd z.j.A v ≤ z.readyBy) :
    Zone z.j.A z.j.issuer (z.r.point z.j.A z.e.left (i+1)) (armed z.j.A v) (stepEnd z.j.A v) := by
  have id₀ := (z.r.motion k).2.1.trans_le z.r.inside
  have high : 4*z.j.M.P.upper ≤ armed z.j.A v :=
    (mul_le_mul_of_nonneg_right (by norm_num : (4:Time) ≤ 79) zero_le).trans le_add_self
  refine ⟨z.j.ground,sharp z.j.s,high,?_,?_⟩
  · intro y lo u left right
    exact (z.inspected g id₀ lo ((l.trans le_self_add).trans_lt left) (right.trans e)).2
  intro y lo u left right w
  have lower : z.j.M.P.upper ≤ armed z.j.A v := by
    rw [← one_mul z.j.M.P.upper]
    exact le_trans (mul_le_mul_of_nonneg_right (by norm_num : (1:Time) ≤ 4) zero_le) high
  exact z.j.sourced_at (lower.trans_lt left)
    (z.inspected g id₀ (y:=y) (by
      change |y-Seventeen.baseAt z.j.A z.e.left (z.r.addr (i+1))| < z.j.M.B at lo
      omega) (((l.trans le_self_add).trans_lt left).trans_le le_self_add) (right.trans e)).2 w

end Window
end
end Gacs.Paper.Frontier
