module

public import Gacs.Paper.Gap15.ClockRefugeRun

/-! G · §16.4 → §20.2. Two ordinary intervals separated by at most 61 million dwells cannot roll back by a work period. Use the protected clock in the first interval, carry it across the island, and compare with any pitch in the restarted row. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}


namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)


variable {c : Time}

theorem margin_price (s : Level) (span : c ≤ b+61000000*s.high) :
    c+2820*s.high ≤ b+62000000*s.high := by
  refine (add_le_add span le_rfl).trans ?_
  rw [add_assoc,← add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) zero_le)

theorem protected_comparison {o : Time} (band : j.protectedBand e.y e.a o e.v)
    (f : Gap15.funded j.s) (room : 400000000 ≤ j.s.plan.R)
    (lo : o+j.s.high ≤ a) (warm : a+2*j.s.high ≤ b)
    (left : e.interval a b m) (right : e.interval c t n)
    (bc : b ≤ c) (span : c ≤ b+61000000*j.s.high)
    (late : EarlyStrip.margin j c ≤ t) (tv : t ≤ e.v) :
    e.adjacentPeriods b c t m n := by
  obtain ⟨i,core,clean⟩ := e.refuge band room
  have first := e.body f left
  have second := e.body f right
  have old := first.rows b ⟨le_self_add.trans warm,le_rfl⟩
  have new := second.rows _ ⟨le_self_add,late⟩
  have loss := first.rollback core warm (margin_price j.s span)
    (bc.trans le_self_add) (clean.sub le_rfl lo (late.trans tv))
  have mi := Nat.lt_of_succ_lt first.inside.2
  have ni := Nat.lt_of_succ_lt second.inside.2
  have ii := Nat.lt_of_succ_lt core.inner.2
  have before := pitch_distance (s:=j.s) (n:=j.s.Q) old.2.1 ii m mi
    (by omega) (by omega)
  have after := pitch_distance (s:=j.s) (n:=j.s.Q) new.2.1 ni i ii
    (by omega) (by omega)
  have sz := core.size
  left
  unfold bridgeLimit EarlyStrip.margin
  omega


end Stage.Pending

end
end Gacs.Paper.Frontier
