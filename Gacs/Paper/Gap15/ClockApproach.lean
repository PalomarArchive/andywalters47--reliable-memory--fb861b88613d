module

public import Gacs.Paper.Gap15.ClockRestartRow

/-! G · §16.4 → §20.2. A short initial interruption can be charged once at the root of the alternate path. This preserves actual events and all later movement witnesses. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}


theorem earlier_route (path : Twenty.Route r h a i k d)
    (time : a ≤ u+(n:Time)*s.high) :
    Twenty.Route r h u i k (d+n) := by
  induction path with
  | base i k c end' =>
    apply Twenty.Route.base
    exact (end'.trans (add_le_add_left time _)).trans_eq (by rw [Nat.cast_add]; ring)
  | @step x y l m b cost v _ why after date ih =>
    rw [add_right_comm]
    exact .step ih why after date

theorem Timed.earlier (path : Timed r h a i k d)
    (time : a ≤ u+(n:Time)*s.high) :
    Timed r h u i k (d+n) := by
  obtain ⟨c,f,r⟩ := path
  exact ⟨_,Nat.add_le_add_right f _,earlier_route r time⟩

namespace Stage.BodyStrip
variable {p : Design} {e : ℝ} {j : Stage p e} {o : ℤ} {i : ℕ}
  (s₀ : j.BodyStrip o a b i)

include s₀

theorem approach (time : a ≤ u+(bridgeLimit j.s:Time)*j.s.high)
    (hi : v ≤ b) (now : j.beforeCut o x v) :
    Timed j.r j.h u ⟨x,v⟩ 0 (stripBudget j.s+bridgeLimit j.s) :=
  (j.sweep_timed s₀.fund s₀.inside s₀.dry s₀.safe s₀.warm s₀.low hi now).earlier time

theorem before_end (lo : a ≤ v) (hi : v < b) :
    j.beforeCut o (Nineteen.place j.s o i) v := by
  have row := s₀.rows v ⟨lo,hi.le⟩
  have slot := Nat.lt_of_succ_lt s₀.inside.2
  exact ⟨j.row_resident row slot,lt_trans (Nat.lt_succ_self _)
    (whole_early row s₀.inside slot (s₀.low _ ⟨lo,hi⟩)),.inr (row.2.2 _ slot).2⟩

end Stage.BodyStrip

end
end Gacs.Paper.Frontier
