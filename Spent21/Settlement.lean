module

public import Spent21.Young
public import Gacs.Paper.Frontier.DuetSettleWindow

/-! Reconnect the body by its last stock date, then certify settlement
and a genuine candidate on the original lower band. The deadline may
equal the terminal date. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


open Spine.Passage.Chain
variable {d : Time}

theorem BrokenRow.reserve (dry : BrokenRow j o d p t) (after : p ≤ v) (done : v ≤ t) :
    Nineteen.reserve j.s j.L j.h o v := by
  rintro y l r ⟨z,near,bad⟩
  have margin : d+56000001*j.s.high ≤ p :=
    (add_le_add le_self_add (mul_le_mul_of_nonneg_right
      (by norm_num : (56000001:Time) ≤ 56000010) zero_le)).trans dry.paid
  have bound := lt_of_add_lt_add_right ((margin.trans after).trans_lt l)
  refine dry.dry z ?_ y (bound.trans_le le_self_add) (r.trans (add_le_add_left done _)) bad
  rw [Ten.in_I] at near
  simp only [Bool.false_eq_true,ite_false] at near
  unfold Stage.reach
  omega

namespace ReturnRow
variable (seed : ReturnRow j o p b t a w dye)
include seed

theorem late : 4*j.s.high < b :=
  (le_add_self.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num : (4:Time) ≤ 267) zero_le) a)).trans_lt
    (seed.ready.trans_le (le_self_add.trans seed.date.le))

theorem settling (start : j.startBirth) (owner : LastOwner (g:=g) j o x b t)
    (row : cohort j.r j.h o t) (stock : LastStock (g:=g) j o b t q n)
    (long : w+(j.s.compute:Time)*j.s.low ≤ t) :
    ∃ v, b ≤ v ∧ v+900000000001*j.s.high ≤ q+1+3000000000000*j.s.high ∧
      v+900000000001*j.s.high < w+(j.s.compute:Time)*j.s.low ∧ Settling (g:=g) j o v := by
  have date := seed.date
  have before : w ≤ b := le_self_add.trans date.le
  have late := seed.late
  have unit : 1 ≤ j.s.high := by
    unfold Level.high
    exact_mod_cast (show 1 ≤ Eleven.upper j.s.plan.R j.s.n from
      (scales_pos j.s.plan.large j.s.n).2.2)
  have margin := (pays stock date).2.2.1
  have ready : q+1+3014000000000*j.s.high < w+(j.s.compute:Time)*j.s.low := by
    apply lt_of_le_of_lt _ margin
    rw [add_assoc]
    apply add_le_add_right
    refine (add_le_add_left unit _).trans ?_
    rw [←one_add_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have window : Extended (g:=g) j o (q+1) t := by
    refine ⟨seed.coverage (before.trans (stock.after.trans le_self_add)) le_rfl,row,late.le.trans (stock.after.trans le_self_add),stock.stop,
      ready.le.trans long,?_⟩
    intro z range y present
    obtain ⟨k,ok,rfl⟩ := Cradle.Splice.spot present
    have prior := range.2.trans_lt ready
    have low := seed.young
      (before.trans (stock.after.trans (le_self_add.trans range.1))) (prior.le.trans long)
      prior ok present
    have := Cradle.Glass.half j.s
    omega
  obtain ⟨v,first,stop,full⟩ := Spine.Passage.Chain.body window
  have bv := stock.after.trans (le_self_add.trans (le_self_add.trans first))
  have soon := stop.trans_lt ((add_le_add_right (mul_le_mul_of_nonneg_right
    (by norm_num) zero_le) _).trans_lt ready)
  exact ⟨v,bv,stop,soon,full,
    seed.sideAge start owner.1 stock window first (le_self_add.trans stop)⟩

theorem settledCandidate (start₀ : j.startBirth) (owner : LastOwner (g:=g) j o x b t)
    (row₀ : cohort j.r j.h o t) (stock : LastStock (g:=g) j o b t q n)
    (long : w+(j.s.compute:Time)*j.s.low ≤ t) (dry : BrokenRow j o d p t) :
    ∃ k, b ≤ k ∧ k ≤ q+1+3000000000000*j.s.high ∧
      k < w+(j.s.compute:Time)*j.s.low ∧ candidate j.r j.h o k ∧ patient j.r j.h o k := by
  obtain ⟨v,start,limit,soon,band⟩ := seed.settling start₀ owner row₀ stock long
  have stop := soon.le.trans long
  have wb := le_self_add.trans seed.date.le
  have warm := seed.ready
  have floor := seed.floor
  have past := seed.start.trans (le_self_add.trans (warm.le.trans (wb.trans start)))
  have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have middle : j.s.Q/2 < j.s.Q := by have := (stages j.s).1;omega
  let endAt := v+900000000001*j.s.high
  obtain ⟨row,i,site,young⟩ := band
  have room : v ≤ endAt := le_self_add
  have base : w ≤ v := wb.trans start
  have lowStart := row v ⟨le_rfl,room⟩
  have near := pitch_distance (n:=j.s.Q/2) lowStart.2.1 site _ middle (by omega) (by omega)
  obtain ⟨y,early,late,cand,_⟩ := Stage.WindowCost.LiveWindow.stamp
    (j:=j) (dry.reserve (past.trans le_self_add) stop) (row _ ⟨room,le_rfl⟩)
  have margin : v+settleSpan j.s ≤ y := by
    apply le_of_add_le_add_right
    refine le_trans ?_ late.le
    rw [add_assoc]
    refine add_le_add le_rfl ((add_le_add (settle_cap j.s) le_rfl).trans ?_)
    rw [←add_one_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  refine ⟨y,start.trans (le_self_add.trans margin),early.trans limit,early.trans_lt soon,cand,?_⟩
  intro h hy bound
  have vh := le_of_add_le_add_right (margin.trans bound)
  have hEnd := hy.trans early
  refine ⟨row h ⟨vh,hEnd⟩,?_⟩
  let x := pitch j o (j.s.Q/2)
  have seen : Seventeen.MemberRun j.A x v h := by
    refine ⟨j.ground,vh,fun u range => ((row u ⟨range.1,range.2.trans hEnd⟩).2.2 _ middle).2,?_⟩
    intro u range
    have aw : a ≤ w := le_self_add.trans warm.le
    have area : Search j.s j.L j.h x u u :=
      ⟨seed.window.clear u ((range.2.trans hEnd).trans stop) ((past.trans range.1).trans le_self_add) _ middle,
        floor.trans (aw.trans (base.trans range.1)),le_self_add⟩
    exact (j.see area (by simp) le_rfl le_rfl u le_rfl (lt_add_of_pos_right _ pos)).2
  have drift := j.body_drift seen (n:=900000000001) (by simpa only [Nat.cast_ofNat] using hEnd) (by
    intro y when
    have late := when.2.trans hEnd
    have age := seed.young (base.trans when.1)
      (late.trans stop) (late.trans_lt soon) middle (Sprout.stamped (row y ⟨when.1,late⟩).cohort middle)
    change posAge j x y < j.s.U-1
    exact age.trans_le (by have := Cradle.Glass.half j.s;omega))
  change posAge j x h ≤ posAge j x v + 2*900000000001 + 2 at drift
  change posAge j x v ≤ posAge j (pitch j o i) v + j.s.Q/2 at near
  change 4*posAge j x h ≤ 3*j.s.Q
  omega

end ReturnRow

end
end Gacs.Paper.Frontier.Cradle.Glass
