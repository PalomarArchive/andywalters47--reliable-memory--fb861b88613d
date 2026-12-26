module

public import Gacs.Paper.Time19.LaterFlag

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Pending WorkBand
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
noncomputable section

variable {D : Design} {δ : ℝ} {j : Stage D δ} {o : ℤ}
  {lo hi t v w q r z a u : Time} {pivot : ℕ}

variable {S : Type} {f : History ℤ S} {m : ℕ}
    (p : PairGrid f o o lo hi) (index : m < p.n) (stamp : switch f o t)

include p index stamp

theorem betweenCalls (early : p.date m < t) (before : t < p.date (m+1)) : False := by
  obtain ⟨i,_,eq⟩ := (p.exactDates t).mp ⟨(p.point index.le).1.trans early.le,
    before.le.trans (p.point index).2.1,.inr (.inr (.inl stamp))⟩
  rcases lt_or_ge m i with after|prior
  · exact before.not_ge ((p.increasing after).trans_eq eq)
  exact early.not_ge (eq.ge.trans (p.increasing prior))

theorem sameDate (right : rightConstant f) (finite : finiteSwitches f)
    (same : f o (p.date (m+1)) = f o (p.date m)) :
    t ≤ p.date m ↔ t ≤ p.date (m+1) := by
  refine ⟨fun low => low.trans (p.increasing (Nat.le_succ _)),fun stop => ?_⟩
  by_contra! early
  rcases stop.eq_or_lt with eq|before
  · subst t
    rcases stamp with z|⟨x,⟨u,prior,held⟩,ne⟩
    · exact early.not_ge (z.le.trans zero_le)
    obtain ⟨w,low,high⟩ := exists_between (max_lt prior early)
    exact ne (same.trans ((p.seen right finite index (le_of_lt (lt_of_le_of_lt
      (le_max_right _ _) low)) high).symm.trans (held _ ((le_max_left _ _).trans_lt low) high)))
  exact betweenCalls p index stamp early before

theorem readDate (before : q < p.date (m+1))
    (stable : q < t → t < p.date (m+1) → ¬switch f o t) :
    t ≤ p.date m ↔ t ≤ q := by
  constructor
  · intro low
    exact le_of_not_gt fun early => stable early
      (low.trans_lt (p.strict m _ (Nat.lt_succ_self _) index)) stamp
  intro low
  exact le_of_not_gt fun early => betweenCalls p index stamp early (low.trans_lt before)

end
end Gacs.Paper.Frontier.Time19
