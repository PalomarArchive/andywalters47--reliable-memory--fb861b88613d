module

public import Gacs.Paper.Frontier.DuetPostStrikeGoal

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

/-- At twenty H after an impact, every subsequent backward/forward
test lies beyond the fifteen-H island, including the previous read. -/
theorem paidBirth : PaidBirth := by
  intro g j o y t z a birth hit fee span
  have hi := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have pos := (limits j.s.next).2.2.1.trans_le (limits j.s.next).2.2.2.1
  have scale : 4*j.s.high ≤ j.s.next.high := le_add_self.trans (Stage.Closed.look_margin _)
  have open₀ := birth.2
  have floor : 2*j.s.high ≤ a :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 20) zero_le).trans
      (le_add_self.trans fee)
  refine ⟨floor,span,?_⟩
  intro k on x near
  have inspect {p : ℤ} (side : |p-x| ≤ (j.s.B:ℤ)) {v : Time} (date : v ∈ Set.Icc a t) :
      viewed j.A p v := by
    intro u before seen
    change v < u+j.s.high at seen
    have late : j.s.high < u := lt_of_add_lt_add_right
      ((two_mul j.s.high).symm.le.trans_lt ((floor.trans date.1).trans_lt seen))
    have guards : Fourteen.guard j.M j.h p u true := by
      apply Fourteen.cover
      rintro w lo up ⟨l,loc,hurt⟩
      change u < w+4*j.s.high at lo
      change w ≤ u+3*j.s.high at up
      have mid : l ∈ Ten.I j.s.next.B o false :=
        protected_pitch on (by rw [sub_self,abs_zero];exact_mod_cast (limits j.s).2.1)
          (strip_site near side loc)
      have recent : Ten.active j.s.next.high 0 w := by
        refine ⟨by positivity,?_⟩
        have lag := before.trans date.2
        have d : t ≤ j.s.next.high := birth.1
        have short : 3*j.s.high ≤ j.s.next.high :=
          (mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 4) zero_le).trans scale
        rw [zero_add]
        refine up.trans ((add_le_add (lag.trans d) short).trans ?_)
        rw [←two_mul]
        exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
      have dist : |y-l| < 4*(j.s.next.B:ℤ) := by
        have a₀ := Ten.in_I.mp hit.1
        have b₀ := Ten.in_I.mp mid
        simp only [Bool.false_eq_true,ite_false] at a₀ b₀
        rw [abs_lt];omega
      have close := (Twenty.grouped j.r j.h open₀ hit ⟨mid,recent,hurt⟩ dist).2
      unfold Twenty.narrow at close
      have below := date.1
      have err := (abs_lt.mp close).1
      rify at fee below seen lo ⊢
      linarith only [err,fee,below,seen,lo]
    exact ⟨⟨fun _ small => (late.not_ge small).elim,fun _ => guards⟩,guards⟩
  have own := fun v date => inspect (p:=x) (by simp) (v:=v) date
  refine ⟨⟨j.ground,rfl,rfl,rfl,?_,?_,?_⟩,own⟩
  · exact le_self_add.trans ((two_mul _).symm.le.trans floor)
  · intro v range _
    exact own v ⟨range.1.le,range.2⟩ v le_rfl (lt_add_of_pos_right _ hi)
  intro dir v date
  apply inspect _ date
  change |Ten.shift x dir j.s.B-x| ≤ _
  cases dir <;> simp [Ten.shift,sub_eq_add_neg,add_right_comm]

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

