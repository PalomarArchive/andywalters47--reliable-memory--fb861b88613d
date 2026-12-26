module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetImpactPollGoal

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

variable {y : ℤ} {l : Fin 3}

namespace FirstInk
variable {x X : ℤ} {p q : Time} {n : ℕ}

open Ridge Ridge.Barrier
variable {O : ℤ} {D : Bool}


open Stage.RecoveryWindow


open Spread
variable {m : ℕ} {dir : Bool}


namespace Impact
open Seventeen.Locus
variable {O : ℤ} {D : Bool}

theorem width (j : MachineStage g) :
    1000000000000*j.s.high ≤ (j.s.Q:Time)*j.s.high :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast (show 1000000000000 ≤ j.s.Q by
    have := stockWidth j;omega)) zero_le

theorem positive (j : MachineStage g) : 0 < j.s.high :=
  lt_of_lt_of_le (by norm_num) (oneHigh j)

/-- The protected far strip would already have a visible
member during the short return interval if the peak were
early. Its unstruck past rules that out. -/
theorem Peak.lag (peak : Peak (g:=g) j o t q i n)
    (init : j.startBirth) (birth : j.startNear o t) (cap : captures j.r j.h o t)
    (hit : hitAt j.s j.L j.h o 0 false y z) :
    9000000*(j.s.Q:Time)*j.s.high < q := by
  have start := (peak.interval init birth cap).1
  obtain ⟨m,zone,dry⟩ := refuge birth hit
  have pos := positive j
  have unit := oneHigh j
  have wide := width j
  have bound : reachSpan j.s < q+1+4000000000*j.s.high := by
    rcases lt_or_ge t (q+1) with early|enough
    · exact (firstLag init birth cap).trans_le (early.le.trans le_self_add)
    obtain ⟨b,bt,_,cost,mem⟩ := zone.early cap
      (le_trans (mul_le_mul_of_nonneg_right (by norm_num) zero_le) (start.trans le_self_add))
      enough (peak.last m zone)
    exact (captureLag (y:=o) init (dry b bt) mem.2 (fun _ _ => mem)).trans_le cost
  unfold reachSpan at bound
  rw [mul_assoc] at bound ⊢
  rify at pos unit wide bound ⊢;linarith only [pos,unit,wide,bound]

/-- The charged post-hit history can end at any earlier
observation. No duration hypothesis on the final capture. -/
theorem post (birth : j.startNear o t)
    (hit : hitAt j.s j.L j.h o 0 false y z) (stop : b ≤ t)
    (fee : z+20*j.s.high ≤ a) (span : b ≤ a+reachSpan j.s) :
    PaidRow (g:=g) j o a b := by
  have hi := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have pos := (limits j.s.next).2.2.1.trans_le (limits j.s.next).2.2.2.1
  have scale : 4*j.s.high ≤ j.s.next.high := le_add_self.trans (Stage.Closed.look_margin _)
  have open₀ := birth.2
  have floor : 2*j.s.high ≤ a :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 20) zero_le).trans
      (le_add_self.trans fee)
  refine ⟨floor,span,?_⟩
  intro k on x near
  have inspect {p : ℤ} (side : |p-x| ≤ (j.s.B:ℤ)) {v : Time} (date : v ∈ Set.Icc a b) :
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
        have d : b ≤ j.s.next.high := stop.trans birth.1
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
end Impact


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

