module

public import Gacs.Paper.S17.WarmDomain
public import Gacs.Paper.Gap15.ClearArea

/-! §17.2. The longer observation includes the end neighbors and all delayed reads. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

namespace RecoveryWindow
variable (e : j.RecoveryWindow)

/-- From twenty upper dwells after a genuine hit, the entire
body plus its two outside ports has the required clear test
through the available healing interval. The bound uses the
direct guard and does not charge damage outside it. -/
theorem healing_area (hit : e.impact v) (length : v+60000000*j.s.high < e.v) :
    clearArea j.A (e.y-2*j.M.B) (e.y+((j.s.Q:ℤ)+2)*j.M.B)
      (v+20*j.s.high) (v+60000000*j.s.high) := by
  intro y t lo hi late finish bad
  have width : 210*(j.s.B:ℤ) ≤ (j.s.Q:ℤ)*j.s.B :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (stages j.s).1) (by positivity)
  have site : y ∈ Ten.I j.s.next.B e.y false := by
    change 10*(e.y-2*j.s.B)-31*j.s.B ≤ 10*y at lo
    change 10*y < 10*(e.y+((j.s.Q:ℤ)+2)*j.s.B)+41*j.s.B at hi
    rw [Ten.in_I,(limits j.s).1,Nat.cast_mul]
    simp only [Bool.false_eq_true,ite_false]
    rw [add_mul] at hi
    omega
  change v+20*j.s.high < t+5*j.s.high at late
  have far : v+15*j.s.high < t := by
    suffices v+15*j.s.high+5*j.s.high < t+5*j.s.high from lt_of_add_lt_add_right this
    rwa [add_assoc,←add_mul,show (15:Time)+5=20 by norm_num]
  have within : Ten.active j.s.next.high e.a t := by
    have left := hit.1.trans (le_self_add.trans_lt far)
    exact ⟨e.early t (left.trans_le le_self_add),
      finish.trans ((add_le_add_left length.le _).trans e.stop)⟩
  exact far.not_ge (e.close_by hit ⟨y,site,within,bad⟩).2.le

end RecoveryWindow

end Stage

end
end Gacs.Paper.Frontier
