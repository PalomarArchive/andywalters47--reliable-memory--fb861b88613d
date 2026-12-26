module

public import Post21.Young

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Post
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

open Ridge Ridge.Barrier Damage
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d : Time} {scar : Fin 2 → ℕ}

open Spine.Passage.Chain
namespace Seed
variable (seed : Seed j o b t a w dye)
include seed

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
    (long : w+(j.s.compute:Time)*j.s.low ≤ t) 
    (reserve : ∀ h, b ≤ h → h ≤ t → Nineteen.reserve j.s j.L j.h o h) :
    ∃ k, b ≤ k ∧ k ≤ q+1+3000000000000*j.s.high ∧
      k < w+(j.s.compute:Time)*j.s.low ∧ candidate j.r j.h o k ∧ patient j.r j.h o k := by
  obtain ⟨v,start,limit,soon,band⟩ := seed.settling start₀ owner row₀ stock long
  have stop := soon.le.trans long
  have wb := le_self_add.trans seed.date.le
  have warm := seed.ready
  have floor := seed.floor
  have past : a ≤ v := le_self_add.trans (warm.le.trans (wb.trans start))
  have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have middle : j.s.Q/2 < j.s.Q := by have := (stages j.s).1;omega
  let endAt := v+900000000001*j.s.high
  obtain ⟨row,i,site,young⟩ := band
  have room : v ≤ endAt := le_self_add
  have base : w ≤ v := wb.trans start
  have lowStart := row v ⟨le_rfl,room⟩
  have near := pitch_distance (n:=j.s.Q/2) lowStart.2.1 site _ middle (by omega) (by omega)
  obtain ⟨y,early,late,cand,_⟩ := Stage.WindowCost.LiveWindow.stamp
    (j:=j) (reserve _ (start.trans le_self_add) stop) (row _ ⟨room,le_rfl⟩)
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
    exact (seed.view (past.trans range.1) ((range.2.trans hEnd).trans stop) middle u le_rfl (lt_add_of_pos_right _ pos)).2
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

end Seed

end
end Gacs.Paper.Frontier.Cradle.Glass.Post
