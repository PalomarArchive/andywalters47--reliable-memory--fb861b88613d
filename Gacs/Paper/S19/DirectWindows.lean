module

public import Gacs.Paper.S19.Collar

/-! §20.2 renewal. Deterministic dates with full damage clearance after at most one interruption. -/

@[expose] public section

namespace Gacs.Paper.Nineteen
open MeasureTheory Eleven SelfOrg Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L A : Layer} {r : Reader s L A} {h : History ℤ L.S}
    {x y z : ℤ} {a b t u v : Time}

/-- The reserved dates cover the real split lookback of a
candidate, one lower dwell further back for its last switch,
and the three upper dwells needed by the direct tests. -/
def reserve (s : Level) (L : Layer) (h : History ℤ L.S) (x : ℤ) (t : Time) :=
  ∀ v, t < v+56000001*s.high → v ≤ t+3*s.high →
    ¬Ten.affects L.L s.next.B h x v false

/-- The numerical reserve pays exactly the original split-t,
with one extra upper dwell for an asynchronous stamp. -/
theorem split_reserve (s : Level) :
    Fifteen.splitT Fifteen.paidIsland s.high + s.high ≤ 56000001*s.high := by
  rw [Fifteen.splitT,tau,←mul_assoc,← add_one_mul]
  have p : Fifteen.splitN Fifteen.paidIsland = 19668 := by decide
  rw [p,show p₂ = 2838 by rfl]
  exact mul_le_mul_of_nonneg_right (by norm_num) zero_le

/-- Every chosen date at most one dwell before a protected
reading passes the complete revised injury check. -/
theorem reserve.unhurt_before (w : reserve s L h x t) (lo : t < v+s.high) (hi : v ≤ t) :
    unhurt s L h x v := by
  intro y i a av span hit
  refine w a ?_ (av.trans (add_le_add_left hi _)) ⟨y,i,hit⟩
  refine lo.trans ((add_lt_add_left span _).trans_le ?_)
  rw [add_assoc]
  exact add_le_add_right (split_reserve s) _

/-- The direct test at the left endpoint pitch lies inside
the same guard. -/
theorem reserve.direct (w : reserve s L h x t) :
    Ten.clear L.L s.B s.high h x t false := by
  rintro a ⟨l,k⟩ ⟨y,hit,damage⟩
  apply w a (l.trans_le (add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 56000001) zero_le) _)) k
  refine ⟨y,?_,damage⟩
  rw [Ten.in_I] at hit ⊢
  simp only [Bool.false_eq_true,ite_false] at hit ⊢
  have scale : s.B ≤ s.next.B := by
    rw [(limits s).1]
    exact Nat.le_mul_of_pos_left _ (by have := (stages s).1;omega)
  omega

end
end Gacs.Paper.Nineteen
