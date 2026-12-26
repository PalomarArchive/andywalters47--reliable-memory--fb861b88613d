module

public import Gacs.Paper.Frontier.ReachSpace

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal Control
noncomputable section

namespace Reach
open Stage
variable {p : Design} {d : ℝ} {j : Stage p d} {x y z : ℤ} {b t : Time}

/-- The unoccupied facing sector is precisely the objection needed
by the five-dwell check at the adjacent prospective base. -/
theorem ahead (init : j.startBirth) (quick : j.startQuick)
    (safe : SelfOrg.safe j.w j.n y 0 t (9*B p.plan.R j.n))
    (sw : switch j.h z b) (born : Ten.birth j.M.L j.h z b)
    (near : |z-y| < 2*(j.M.B:ℤ)) (endAt : b+22*j.M.P.upper ≤ t) :
    ∃ r ≤ t, touches (shown p.orbit) j.w j.n y r := by
  by_contra! away
  have bt := le_trans le_self_add endAt
  have distance : (j.M.B:ℤ) ≤ |z-y| := by
    by_contra! e
    exact away b bt ⟨z,_,e,j.display.mpr ⟨born.1,rfl⟩⟩
  let i := decide (z ≤ y)
  have aim : if i then z+j.M.B ≤ y ∧ y < z+2*(j.M.B:ℤ)
         else y+j.M.B ≤ z ∧ z < y+2*(j.M.B:ℤ) := by
    rw [abs_lt] at near
    rw [le_abs] at distance
    by_cases q : z ≤ y <;> simp [i,q] <;> omega
  let w := Ten.shift z i j.M.B
  have zone : ∀ r ≤ t, screened j z r := by
    intro r rt x xz v vr
    exact paidGuard safe x (by rw [abs_le] at xz ⊢; rw [abs_lt] at near; omega) v (vr.trans rt)
  obtain ⟨fresh,ready⟩ := loaded init quick (here (zone _ bt) _ le_rfl) born
  have le25 : b+22*j.M.P.upper ≤ b+29*j.M.P.upper := by
    rw [←NNReal.coe_le_coe]; push_cast; linarith [NNReal.coe_nonneg j.M.P.upper]
  have alive := service init (zone _ endAt) fresh le25
  have vac (v : Time) (l : b ≤ v) (u : v ≤ b+22*j.M.P.upper) (x : ℤ)
      (e : Ten.nearSide j.M.B z i x) : ¬ j.present x v :=
    emptyFront aim (alive.occupied _ l u) (away v (u.trans endAt)) e
  let a := b+17*j.M.P.upper
  have finish : a+5*j.M.P.upper = b+22*j.M.P.upper := by unfold a; ring
  have base : ∀ q, |q-w| ≤ 2*(j.M.B:ℤ) → ∀ v, a ≤ v → v ≤ a+(3:Time)*j.M.P.upper →
      Fourteen.guard j.M j.h q v true := by
    intro q hq v _ va
    have vt : v ≤ t := (va.trans ((add_le_add_right (mul_le_mul_of_nonneg_right
      (show (3:Time) ≤ 5 by norm_num) zero_le) _).trans finish.le)).trans endAt
    refine paidGuard safe q ?_ v vt
    have wy : |w-y| < 2*(j.M.B:ℤ) := by
      rw [abs_lt] at near ⊢
      unfold w
      cases hi : i <;> simp [hi,Ten.shift] at aim ⊢ <;> omega
    have := abs_sub_le q w y
    omega
  have none (r : Time) (ar : a ≤ r) (ur : r ≤ a+5*j.M.P.upper)
      (x : ℤ) (k : |x-w| < (j.M.B:ℤ)) : ¬j.present x r := by
    apply vac r (le_self_add.trans ar) (ur.trans_eq finish)
    rw [abs_lt] at k
    unfold w at k
    cases hi : i <;> simp [hi,Ten.shift,Ten.nearSide] at k ⊢ <;> omega
  have pos : (0:ℤ) < j.M.B := by exact_mod_cast j.M.width
  apply Stage.no_empty (a := a) ((mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans le_add_self) base (fun _ ar h => none _ ar h w (by simpa using pos))
    (fun _ ar h x _ k => none _ ar h x k)
  refine ⟨i,?_⟩
  intro r ar ur
  have k : r ≤ b+22*j.M.P.upper := by
    rw [←finish]
    rw [←NNReal.coe_le_coe] at ur ⊢; push_cast at ur ⊢
    linarith [NNReal.coe_nonneg j.M.P.upper]
  have shift : Ten.shift w (!i) j.M.B = z := by
    unfold w; cases i <;> simp [Ten.shift]
  rw [shift]
  apply face init (zone _ (k.trans endAt)) fresh sw (k.trans le25) ar (ready _)
  rintro v l h ⟨x,_,o,r,_⟩
  exact vac v l (h.trans k) x r o

end Reach

end
end Gacs.Paper.Frontier
