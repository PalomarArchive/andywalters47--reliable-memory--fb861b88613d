module

public import Gacs.Paper.Gap15.ClockOriginInitial

/-! G · §19.5 → §20.2. The capture test covers every earlier direct hit that could have spoiled a starting guard. A lost launch therefore requires damage strictly after the capture. -/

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


def struckAfter (w u : Time) :=
  ∃ k < j.s.Q, ∃ t ∈ Set.Icc (seedAt j.s w) (u+3*j.s.high), ∃ z q,
    j.strike e.y (leadIn j.s w) e.v z q ∧ |z-Nineteen.place j.s e.y k| ≤ 5*(j.s.B:ℤ) ∧
    ¬guard j.M j.h (Nineteen.place j.s e.y k) t true ∧ w < q ∧ q ≤ u+6*j.s.high

theorem hit_price (s : Level) : 6*s.high ≤ Fifteen.splitT Fifteen.paidIsland s.high := by
  have c : Fifteen.splitN Fifteen.paidIsland = 19668 := by decide
  have r : p₂ = 2838 := rfl
  rw [Fifteen.splitT,tau,c,r,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) zero_le

namespace Record
variable {e} (d : e.Record e.v w v)
include d

theorem first_hit (cost : 3*j.s.high ≤ w)
    (stop : u+3*j.s.high ≤ e.v)
    (bad : ¬j.pitchGuard e.y (seedAt j.s w) (u+3*j.s.high)) : e.struckAfter w u := by
  unfold pitchGuard at bad
  push Not at bad
  obtain ⟨k,on,t,g,fail⟩ := bad
  obtain ⟨z,q,h,close⟩ := e.cone_hit (o:=leadIn j.s w) on g.1 g.2 fail
  have next : w < q := by
    by_contra! prior
    have a := test_band (s:=j.s) (x:=e.y) on (y:=Nineteen.place j.s e.y k) (by simp) close
    apply d.word.1.1.1.2.1 z a q (prior.trans le_self_add) _ h.2.2.2
    have start : leadIn j.s w + 3*j.s.high = w := tsub_add_cancel_of_le cost
    rw [←start]
    exact (add_lt_add_left h.2.1 _).trans_le (by
      rw [add_assoc,←add_mul,show (3:Time)+3=6 by norm_num]
      exact add_le_add le_rfl (hit_price _))
  refine ⟨k,on,t,g,z,q,⟨h.1,h.2.1,h.2.2.1.trans (add_le_add_left stop _),h.2.2.2⟩,
    close,fail,next,h.2.2.1.trans_eq ?_⟩
  ring

end Record

end Stage.Pending

end
end Gacs.Paper.Frontier
