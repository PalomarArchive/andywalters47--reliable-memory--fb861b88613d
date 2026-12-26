module

public import Estuary23.WetDisplay23
public import Estuary23.SliceEarly23
public import Gacs.Paper.Gap15.ClockMargins
public import Passage22.Reserve
public import Tide23.Slab

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Harbor
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Stage.Pending WorkBand WorkBand.Cycle
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1100000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New} {o x y : ℤ} {u T z : Time}
variable (p : Charge j e o T x z)
include p

theorem Charge.front (near : |o-e.x| ≤ (j.s.next.B:ℤ)) (start : T ≤ u+j.s.next.high)
    (early : u ≤ T) (dry : j.clearBand o e.a T) :
    j.clearBand o (leadIn j.s u) T := by
  have funds : 1000*j.s.high ≤ j.s.next.high :=
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le : 1000*j.s.high ≤ 100000000000*j.s.high).trans
      ((Tide.large_half j).trans ((le_mul_of_one_le_left zero_le (by norm_num)).trans
        (passage_room j.s (Assembly.receiver.room g))))
  have pos := Tide.high_pos j
  have begin := e.late
  change e.a+j.s.next.high < e.v at begin
  have budget := p.budget
  have tail : T ≤ z := by
    rcases p.after₀ with cost|cost
    · exact cost
    by_contra! earlier
    exact dry x p.near z (lt_of_lt_of_le (lt_of_add_lt_add_right (begin.trans_le cost)) le_self_add)
      (earlier.le.trans le_self_add) p.hit
  have endAt := p.act.2
  have anchor : u ≤ leadIn j.s u+3*j.s.high := le_tsub_add
  have left : e.a+3*j.s.high < leadIn j.s u+2*j.s.next.high := by
    rify at funds pos begin budget anchor start ⊢
    linarith only [funds,pos,begin,budget,anchor,start]
  let b := e.a+3*j.s.next.high-3*j.s.high
  have eq : b+3*j.s.high=e.a+3*j.s.next.high :=
    tsub_add_cancel_of_le (by rify at funds pos ⊢;linarith only [funds,pos,NNReal.coe_nonneg e.a])
  have covered := j.flank_watch e.wideAt near left eq.le
  have above : leadIn j.s u < z+3*j.s.high :=
    (tsub_le_self.trans (early.trans tail)).trans_lt (lt_add_of_pos_right _ (by positivity))
  have seen : j.strike o (leadIn j.s u) b x z := ⟨p.near,above,endAt.trans eq.ge,p.hit⟩
  intro i loc t low high bad
  have paidEnd : e.v ≤ e.a+2*j.s.next.high := e.soon
  have cap : T+3*j.s.high ≤ b+3*j.s.high := by
    rw [eq]
    have old := p.recent
    rify at funds pos old paidEnd ⊢
    linarith only [old,paidEnd,funds,pos]
  have next : j.strike o (leadIn j.s u) b i t := ⟨loc,low,high.trans cap,bad⟩
  have close := (j.near_hit covered seen next).2.2
  have time : e.a < t+3*j.s.high := by
    rify at funds pos tail begin budget close ⊢;linarith only [funds,pos,tail,begin,budget,close]
  exact dry i loc t time high bad

theorem Charge.ranged (k : j.Task) (side : k.x = o) (near : |o-e.x| ≤ (j.s.next.B:ℤ))
    (early : k.u ≤ T) (live : j.U.L.present (decoded j.r j.h o T))
    (still : ∀ t ∈ Set.Icc k.u T, decoded j.r j.h o t = decoded j.r j.h o T)
    (dry : j.clearBand o e.a T) (mem : belonging j.A o y T)
    (late : j.s.process+4*j.s.Q < (j.data y T).core.val.age.val) :
    3*j.s.high ≤ k.u ∧ j.clearBand k.x (leadIn j.s k.u) T ∧
    ∃ D, Range j k.x k.u T D := by
  subst o
  have past := p.front near (p.timely live early (fun t a b => still t ⟨a,b⟩)) early dry
  have cost : 3*j.s.high ≤ k.u := by
    by_contra! short
    have zero : leadIn j.s k.u = 0 := tsub_eq_zero_of_le short.le
    have big : 400000000 ≤ j.s.plan.R := le_trans (by decide) (Assembly.receiver.room g)
    have on : 0 < j.s.Q := by have := (stages j.s).1;omega
    apply j.early_stamp p.actual big k.before.1.2.2 on _
      (short.le.trans (mul_le_mul_of_nonneg_right (by norm_num) zero_le))
    intro w inside t time _ bad
    have h := Nineteen.test_interior on inside
    rw [Ten.in_I] at h
    simp only [Bool.false_eq_true,ite_false] at h
    have loc : j.reach k.x w := by unfold Stage.reach;omega
    apply past w loc t _ (time.trans (add_le_add_left early _)) bad
    rw [zero]
    have := Tide.high_pos j
    positivity
  exact ⟨cost,past,truncate (Loading.Post.firstCut (Ribbon.receiver305 g) j k
    (Assembly.receiver.room g) p.actual) cost past early mem late⟩
end
end Gacs.Paper.Frontier.Cradle.Glass.Harbor
