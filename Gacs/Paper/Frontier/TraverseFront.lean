module

public import Gacs.Paper.Frontier.TraverseYoung

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal Control
noncomputable section

namespace Traverse
open Control Stage
set_option maxHeartbeats 820000
variable {p : Design} {δ : ℝ} {j : Stage p δ} {x y z : ℤ} {a t b u : Time} {i : Bool} {n : ℕ}
local notation "H" => j.M.P.upper
local notation "L" => j.M.P.lower
local notation "B₀" => j.M.B

theorem freshEdge (late : H < a) (buf : a+H ≤ b)
    (g : paid j x a t) (endAt : b+22*H ≤ t)
    (sw : switch j.h x b) (born : Ten.birth j.M.L j.h x b) :
    encounter j x i a t := by
  have ab : a ≤ b := le_self_add.trans buf
  have bt : b ≤ t := le_self_add.trans endAt
  have test := Stage.late_valid (j:=j) (late.trans_le ab) (g.site ⟨ab,bt⟩) born
  have fresh := Stage.initialized (j:=j) test born
  obtain ⟨u,prev,law⟩ := test
  obtain ⟨v,d,o⟩ := born.2
  have ready := (j.fills.start u _ (by rwa [left_unique prev d]) born.1 law).2.2
  have le25 : b+22*H ≤ b+29*H := by
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have alive := service sw late buf (g.sub le_rfl endAt) fresh le25
  let start := b+17*H
  have finish : start+5*H = b+22*H := by unfold start; ring
  have bs : b ≤ start := le_self_add
  apply force (i:=i) ((mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans le_add_self) g (ab.trans bs) (finish.le.trans endAt)
    (fun u l h => alive.occupied _ (bs.trans l) (h.trans finish.le))
  intro no r l h
  have r20 : r ≤ b+22*H :=
    h.trans finish.le
  apply face late buf (g.sub le_rfl (r20.trans endAt)) fresh sw (r20.trans le25) l (ready _)
  rintro q low hi ⟨y,_,occ,side,_⟩
  exact deny no ⟨ab.trans low,hi.trans (r20.trans endAt)⟩
    (alive.occupied _ low (hi.trans r20)) side occ

/-- An arbitrary late occupant either arrived during this short
window or was continuously present. The young edge never needs
a time-zero guard. The old edge owes just a visible bidding span. -/
theorem front : FrontGoal := by
  intro p δ j old x i a t late costed g up
  let s := a+4*j.M.P.upper
  have ab : a+j.M.P.upper ≤ s :=
    add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num)) _
  have as' : a ≤ s := le_self_add.trans ab
  have day : s+999999990*j.M.P.upper ≤ t := by
    refine le_trans ?_ costed
    unfold s cost
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  by_cases whole : ∀ u ∈ Set.Icc s t, j.present x u
  · have localG := g.sub as' (show t ≤ t+22*j.M.P.upper from le_self_add)
    have met : encounter j x i s t := by
      rcases old x i s t (late.trans_le as') day localG whole with m|⟨b,lo,hi,vis⟩
      · exact m
      exact prolonged localG whole lo hi vis
    obtain ⟨w,⟨lo,hi⟩,ok⟩ := met
    exact ⟨w,⟨as'.trans lo,hi.trans le_self_add⟩,ok⟩
  push Not at whole
  obtain ⟨u,hu,missing⟩ := whole
  obtain ⟨b,ub,bt,born,sw,_⟩ :=
    Seventeen.last_birth (M:=j.M) j.ground.regular hu.2 missing up
  exact freshEdge late ((ab.trans hu.1).trans ub.le) g (add_le_add_left bt _) sw born

end Traverse

end
end Gacs.Paper.Frontier
