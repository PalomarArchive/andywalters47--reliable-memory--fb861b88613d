module

public import Gacs.Paper.Gap15.RimWindow
public import Gacs.Paper.Frontier.CallerMotion

/-! §20.2. On an uninterrupted post-decision member column every jump holds age, increments once or wraps at the final age. The read date can lie inside a prior dwell. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

namespace WindowCost
open FinishSpan
variable {j : Stage p e}
namespace LiveWindow
variable (h : LiveWindow j o a b t k)

include h
theorem tick (on : n < j.s.Q) (lo : b ≤ u) (pair : adjacentDates u v) (hi : v ≤ t) :
    let x := atPitch j o u n
    let y := atPitch j o v n
    (y = x ∨ y = x+1) ∨ (x = j.s.U-1 ∧ y = 0) := by
  let x := Nineteen.place j.s o n
  have prev : u ∈ Set.Icc b t := ⟨lo,pair.1.le.trans hi⟩
  have late := lo.trans_lt pair.1
  have now := (h.alive _ ⟨late.le,hi⟩).1
  by_cases jump : j.h x v = j.h x u
  · exact .inl (.inl (congrArg (fun z => (j.r.state z).age.val) jump))
  have changeAt := pair.changed (j:=j) jump
  obtain ⟨w,stamp,next,_⟩ := Thirteen.prior j.ground.regular.finite (zero_le.trans_lt late) changeAt
  have deep : ¬j.fresh a v := by
    intro early
    exact (lt_of_le_of_lt (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 2817) zero_le))
      (h.mature.trans late)).not_ge early
  obtain ⟨live,_,_⟩ := j.rim_prior h.dry (j.rim_self on) deep hi (j.cohort_resident now on) next
  obtain ⟨z,wz,zv,_,_,hit⟩ := observation j.ground.tests j.ground.regular.right
    j.ground.regular.finite stamp next live
      (h.safe n on v ⟨h.earlier.trans late.le,hi⟩)
  have zv' : z < v := (lt_add_of_pos_right _ (by
    have := j.M.P.pos; positivity : 0 < j.M.P.lower/4)).trans_le zv
  have old : j.h x z = j.h x u := by
    rcases le_total u z with l|l
    · exact pair.held l zv' x
    exact (throughout j.ground.regular.right next wz.le zv').trans
      (throughout j.ground.regular.right next (wz.le.trans l) pair.1).symm
  have act : Ten.allowed j.M.L j.M.Tr (j.h x u) (j.h x v) := by
    rw [←old]
    exact ⟨_,rfl,hit⟩
  obtain ⟨_,_,call⟩ := j.side act
  exact Caller.motion call ((h.alive _ prev).1.2 n on).2 (now.2 n on).2 (h.cold n on prev)

end LiveWindow
end WindowCost

end Stage

end
end Gacs.Paper.Frontier

