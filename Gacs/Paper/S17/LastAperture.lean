module

public import Gacs.Paper.S17.Endpoint
public import Gacs.Paper.S17.Pending

/-! §17.2 → last effective reads. The guard at the last switch consumes three additional upper dwells of visible history. Charge these before the overlap's actual observation. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ}
namespace Window
variable (z : Window p d) {u v t : Time} {i : ℕ}

/-- There is time to test the final row at the observation
date of the overlap. No forecast after that date is used. -/
def sightTime := z.joinedBy+3*z.j.M.P.upper ≤ z.e.now

/-- Additional observations after the target row. Only the
same spatial band as the already tested candidate is required. -/
def sightClear :=
  ∀ x, Nineteen.tested z.j.s z.e.left x → ∀ w ≤ z.e.now, z.joinedBy < w →
    w ≤ z.joinedBy+3*z.j.M.P.upper → z.j.h x w ∉ z.j.L.L.bad

/-- Enlarge the original observation interval to the final
date. The candidate test pays for the old part, including
the Purge lookback. The extra guard consumes only its tail. -/
theorem full_band (past : z.recoveryPast) (room : z.sightTime) (tail : z.sightClear) :
    Gap15.clearArea z.j.A (z.e.left-2*z.j.M.B)
      (z.e.left+((z.j.s.Q:ℤ)+2)*z.j.M.B) z.look z.joinedBy := by
  intro y w low high late stop
  by_cases old : w ≤ z.readyBy+3*z.j.M.P.upper
  · exact z.clean_band past y w low high late old
  have cover : Nineteen.tested z.j.s z.e.left y := by
    have width : 210*(z.j.M.B:ℤ) ≤ (z.j.s.Q:ℤ)*z.j.M.B :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (stages z.j.s).1) (by positivity)
    change 10*(z.e.left-2*z.j.M.B)-31*z.j.M.B ≤ 10*y at low
    change 10*y < 10*(z.e.left+((z.j.s.Q:ℤ)+2)*z.j.M.B)+41*z.j.M.B at high
    unfold Nineteen.tested
    change 10*(z.e.left-2*(z.j.s.B:ℤ))-31*z.j.s.B ≤ 10*y at low
    change 10*y < 10*(z.e.left+((z.j.s.Q:ℤ)+2)*z.j.s.B)+41*z.j.s.B at high
    change 210*(z.j.s.B:ℤ) ≤ (z.j.s.Q:ℤ)*z.j.s.B at width
    ring_nf at low high ⊢
    constructor <;> linarith only [low,high,width,show (0:ℤ) ≤ z.j.s.B by positivity]
  rcases le_or_gt w z.joinedBy with before|after
  · apply past y cover w before
    have span : 160*z.j.M.P.upper ≤ Fifteen.splitT Fifteen.paidIsland z.j.s.high := by
      change 160*z.j.s.high ≤ Fifteen.splitT Fifteen.paidIsland z.j.s.high
      have c : Fifteen.splitN Fifteen.paidIsland = 19668 := by decide
      have r : p₂ = 2838 := rfl
      rw [Fifteen.splitT,tau,c,r,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
    exact (add_lt_add_of_lt_of_le
      (le_self_add.trans_lt (lt_of_not_ge old)) span).trans_le le_self_add
  exact tail y cover w (stop.trans room) after stop

/-- On any real address the observational window supplies
both member tests and lower- and upper-dwell clock guards. -/
theorem through_test (past : z.recoveryPast) (room : z.sightTime) (tail : z.sightClear)
    (k : i < z.j.s.Q) (e : z.look < u+z.j.M.P.upper) (l : u ≤ z.joinedBy) :
    Fifteen.tested z.j.A ⟨z.site i,u⟩ ∧ Fourteen.guard z.j.M z.j.h (z.site i) u true := by
  have warm : 2*z.j.M.P.upper ≤ z.look :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 5698) zero_le) le_add_self
  apply (z.full_band past room tail).testedAt warm _ e l
  have a : (0:ℤ) ≤ (i:ℤ)*z.j.M.B := by positivity
  have b : (i:ℤ)*z.j.M.B ≤ (z.j.s.Q:ℤ)*z.j.M.B :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast k.le) (by positivity)
  change _ ≤ z.e.left+(i:ℤ)*z.j.M.B ∧ z.e.left+(i:ℤ)*z.j.M.B ≤ _
  rw [add_mul]
  constructor <;> omega

/-- The latest candidate's own required read is one
of the checked addresses. -/
theorem full_view (past : z.recoveryPast) (room : z.sightTime)
    (tail : z.sightClear) : z.recoveryView := by
  have wide := (stages z.j.s).1
  have l : z.look ≤ z.joinedBy := by
    rw [joinedBy,readyBy,frontBy]
    exact (show z.look ≤ z.a by rw [z.warmed];exact le_self_add).trans
      (le_self_add.trans (le_self_add.trans le_self_add))
  intro u k m
  have ready := z.through_test (i:=0) past room tail (by omega) (l.trans_lt m) k
  have eq : z.site 0 = z.e.left := by
    change z.e.left + ((0:ℕ):ℤ)*z.j.M.B = _
    simp
  rwa [eq] at ready

end Window
end
end Gacs.Paper.Frontier
