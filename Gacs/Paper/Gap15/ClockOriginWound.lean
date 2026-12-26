module

public import Gacs.Paper.Gap15.ClockOriginFirstHit

/-! G · §19.5 → §20.2. A burst straddling the initial settled row either really damages a member and prevents a restart, or the same stored word persists through an actual disagreement after that restart. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m : ℕ} {i j : Event}


namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)


variable {w : Time}


structure Wound (w u : Time) : Prop where
  jump : w ≤ u
  span : u ≤ w+36*j.s.high
  clear : j.clearBand e.y u e.v
  stop : w+62000000*j.s.high ≤ e.v
  direct : e.struckAfter w u
  core : ∃ i, Core j.s i ∧ e.shielded w i
  lost : ¬e.restored w u

namespace Record
variable {e} (d : e.Record e.v w v)
include d

theorem launch (f : Gap15.funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (debt : e.unresolved) (cost : 3*j.s.high ≤ w) (early : e.roomAt w)
    (jump : w ≤ u) (span : u ≤ w+36*j.s.high) (dry : j.clearBand e.y u e.v) :
    e.Wound w u ∨ e.mismatch w u := by
  have stop : w+62000000*j.s.high ≤ e.v := early.trans (e.far room debt).le
  have fresh := d.settled_before cost
  obtain ⟨i,core,kept⟩ := e.shield f (room_of_width j.s room) cost fresh (d.guard room debt) stop
  by_cases back : e.restored w u
  swap
  · have bad := e.launchBad f cost fresh core kept jump span stop back
    have small := (add_le_add span (le_refl (3*j.s.high))).trans
      (show w+36*j.s.high+3*j.s.high ≤ w+62000000*j.s.high by
        rw [add_assoc,←add_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) zero_le))
    exact .inl ⟨jump,span,dry,stop,d.first_hit cost (small.trans stop) bad,⟨i,core,kept⟩,back⟩
  obtain ⟨a,clear,budget,date,row⟩ := back
  have start := jump.trans (le_self_add.trans clear)
  have seed : e.twoWarm a e.v i := by
    refine ⟨core.inner.1,core.inner.2,date,row,?_⟩
    intro t h
    have left : t ≤ a+2820*j.s.high :=
      h.2.trans (add_le_add le_rfl (le_mul_of_one_le_left' (by norm_num)))
    exact (kept t ⟨start.trans h.1,left.trans (margin_price j.s budget)⟩).2
  right
  refine ⟨a,i,clear,budget,core,seed,?_⟩
  apply (d.second f room start clear dry seed).resolve_left
  rintro ⟨t,_,pay,run,_⟩
  have lo := budget.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by norm_num : (61000000:Time) ≤ 62000000) zero_le)).trans early)
  exact debt.2.1 ⟨a,t,i,lo,pay.limit,run⟩

end Record

end Stage.Pending

end
end Gacs.Paper.Frontier
