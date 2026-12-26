module

public import Wait.Divide
public import Centre22.TwoExit

/-! CLAUDE_1, 22 December 2026. §17.5. The passage tools start two hundred thousand dwells
after any strike, whatever the row was doing: a full row up to nine million QH earlier is enough. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Ridge Ridge.Barrier Damage
open Stage.Doom
open Spine Spine.Passage.Chain
open Cradle.Glass.Onset (fullHeat bulk grid heated)
open Cradle.Glass.Onset (bulk)
variable {oY : ℤ} {oA oV : Time}
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b c t u v w d l s z E T o' : Time}
    {i k n m N M : ℕ}

/-- A full row far back in time leaves no old stock right after the strike. -/
theorem wide_no_stock (checked : Coverage (g:=g) j o (d+10*j.s.high) v)
    (columns : FarColumns j o X l v) (floor : 2*j.s.high ≤ l) (eq : l+2*j.s.high = z)
    (zd : z ≤ d) (near : d+1002*j.s.high ≤ z+reachSpan j.s) (body : Nineteen.cohort j.r j.h o z)
    (lo : traceStart j.s d ≤ t) (tv : t ≤ v) (horizon : t ≤ traceEnd j.s d)
    (old : Stock j o x t (stepCost j.s)) : False := by
  obtain ⟨i,on,far,stock⟩ := (old.at_start checked lo tv horizon).cross checked (lo.trans tv) X
  have endAt : bridgeDate j.s d ≤ v :=
    le_trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (by norm_num : (1000:Time) ≤ 200000) zero_le) _) (lo.trans tv)
  have quiet := (columns i on far).inside le_rfl endAt
  have col := j.quiet_column quiet floor
  have past : l+j.s.high < z := by
    rw [←eq,two_mul]
    exact add_lt_add_right (lt_add_of_pos_right _ (Damage.positive j.s)) _
  have thru : z ≤ bridgeDate j.s d := zd.trans le_self_add
  have seen := j.quiet_see quiet floor (le_self_add.trans past.le) thru
  have span : bridgeDate j.s d ≤ l+reachSpan j.s := by
    unfold bridgeDate
    have pos := Damage.positive j.s
    rify at eq near pos ⊢
    linarith only [eq,near,pos]
  have old := col.old_role (j.table (funds j)) j.orders span stock le_rfl past thru seen
  exact old.2 (body.2 i on).2

/-- Columns thirty cells away from the strike are quiet all along. -/
theorem hit_columns (band : j.protectedBand oY oA o' oV)
    (hit : j.strike oY o' oV X c) (first : o'+2*j.s.high ≤ l) (last : v ≤ oV) :
    FarColumns j oY X l v := by
  intro i on far y close t lo hi bad
  have inside : j.reach oY y := by
    have where' := test_interior (s:=j.s) (x:=oY) (z:=y) on (by
      have room : (210:ℤ)*j.s.B ≤ (j.s.next.B:ℤ) := by
        rw [(limits j.s).1]
        exact_mod_cast Nat.mul_le_mul_right j.s.B (stages j.s).1
      change |y-Nineteen.place j.s oY i| ≤ 6*(j.s.B:ℤ) at close
      omega)
    have inside := Ten.in_I.mp where'
    simp only [Bool.false_eq_true,ite_false] at inside
    unfold Stage.reach
    omega
  have other : j.strike oY o' oV y t := by
    refine ⟨inside,?_,hi.trans (add_le_add_left last _),bad⟩
    have := first.trans_lt lo
    rify at this ⊢; linarith only [this]
  have near := (j.near_hit band hit other).1
  unfold Restore.near at near
  rw [abs_eq_max_neg] at far close
  omega

/-- **Swept right after any strike.** One full row up to nine million QH earlier is enough. -/
theorem Strip.hit (init : j.startBirth) (band : j.protectedBand oY oA o' oV)
    (hit : j.strike oY o' oV X s) (row : cohort j.r j.h oY z) (first : o'+4*j.s.high ≤ z)
    (zu : z ≤ u) (near : u ≤ z+9000000*halfRead j.s) (dry : j.clearBand oY u E)
    (link : linkedDates j.r j.h oY c E) (cu : c ≤ u) (Ev : E ≤ oV)
    (far : u+3*halfRead j.s ≤ E) (last : cohort j.r j.h oY E) :
    Strip j oY u (u+200000*j.s.high) E := by
  have pos := Damage.positive j.s
  have wide := Span.wide j
  refine ⟨init,dry,add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) zero_le),?_,last⟩
  obtain ⟨q,_,qb,bq,cand⟩ := link (u+12*j.s.high+(halfRead j.s+halfRead j.s))
    ⟨cu.trans (le_self_add.trans le_self_add),by
      rify at far wide pos ⊢; linarith only [far,wide,pos]⟩
  rw [two_halves] at bq
  have early : u+12*j.s.high ≤ q := (lt_of_add_lt_add_right bq).le
  have later := swept_from dry early cand.2.2 link (cu.trans (le_self_add.trans early)) le_rfl
  obtain ⟨l,ll⟩ := exists_add_of_le (show 2*j.s.high ≤ z by
    rify at first pos ⊢; linarith only [first,pos,NNReal.coe_nonneg o'])
  rw [add_comm] at ll
  have base : o'+2*j.s.high ≤ l := by rify at first ll ⊢; linarith only [first,ll]
  intro v date y home
  rcases le_total (q+57031*j.s.high) v with h|h
  · exact later v ⟨h,date.2⟩ y home
  intro old
  refine wide_no_stock (checked_from dry) (hit_columns band hit base Ev)
    (le_add_self.trans base) ll.symm zu ?_ row date.1 date.2 ?_ ⟨home,old⟩
  · unfold reachSpan
    rw [mul_assoc]
    change _ ≤ z+10000000*halfRead j.s
    rify at near wide pos ⊢; linarith only [near,wide,pos]
  unfold traceEnd
  rify at h qb wide pos ⊢; linarith only [h,qb,wide,pos]

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust

#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.Strip.hit
