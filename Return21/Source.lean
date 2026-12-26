module

public import Return21.Pin
public import Gacs.Paper.Frontier.DuetNewPass

/-! The return gap supplies a single genuine writer at b−500QH.
Survey only at this date and at b. Keep the source even when the
query date falls beyond Compute. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k : ℕ} {dye : Bool}


structure ReturnRow (j : MachineStage g) (o : ℤ) (p b t a w : Time) (dye : Bool) : Prop where
  window : ReturnWindow j o p t
  start : p ≤ a
  floor : 2*j.s.high ≤ a
  ready : a+267*j.s.high < w
  date : w+1033*(j.s.Q:Time)*j.s.high = b
  quote : b = a+1200*(j.s.Q:Time)*j.s.high
  voted : Splice.Voted j o a w dye
  done : b ≤ t

theorem FreshSource.datedSource (src : FreshSource j o p x b t) :
    ∃ a w d, ReturnRow j o p b t a w d ∧
      ∃ u, u+500*(j.s.Q:Time)*j.s.high = b ∧ u < b ∧
        Twelve.colony x (atCell j.A ⟨x,u⟩).toHead = o ∧
        Mature (atCell j.A ⟨x,u⟩) (768*j.s.Q) ∧ beforeFinish (atCell j.A ⟨x,u⟩) ∧
        (atCell j.A ⟨x,u⟩).color = d := by
  have bt := src.owner.2.1
  have first := src.owner.1
  have lag := src.paid
  let M := (j.s.Q:Time)*j.s.high
  have high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have qsize := (stages j.s).1
  have wide : 3*j.s.high ≤ M :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 3 ≤ j.s.Q by omega)) zero_le
  rw [mul_assoc] at lag
  change p+1200*M ≤ b at lag
  have pos : 0 < M := lt_of_lt_of_le (by positivity) wide
  obtain ⟨a,aa⟩ := exists_add_of_le (by
    rify at lag pos ⊢;linarith only [pos,lag,NNReal.coe_nonneg p] : 1200*M ≤ b)
  obtain ⟨u,uu⟩ := exists_add_of_le (by
    rify at lag pos ⊢;linarith only [pos,lag,NNReal.coe_nonneg p] : 500*M ≤ b)
  have pa : p ≤ a := by rw [aa,add_comm] at lag;exact le_of_add_le_add_left lag
  have floor : 2*j.s.high ≤ a :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 1200) zero_le).trans
      (src.ready.trans pa)
  have pu : p ≤ u := pa.trans (by rify at aa uu pos ⊢;linarith only [aa,uu,pos])
  have span : b ≤ a+reachSpan j.s := by
    unfold reachSpan
    rw [mul_assoc]
    change b ≤ a+10000000*M
    rify at aa pos ⊢;linarith only [aa,pos]
  have prev : u < b := by rify at uu pos ⊢;linarith only [uu,pos]
  have price : b+j.s.high ≤ u+512*j.s.Q*j.s.high := by
    rw [mul_assoc]
    change b+j.s.high ≤ u+512*M
    rify at uu pos wide high ⊢;linarith only [uu,pos,wide,high]

  let v := a+600*M
  let w := a+167*M
  have cost : b = v+600*(j.s.Q:Time)*j.s.high := by
    rw [mul_assoc];change b = v+600*M
    rw [aa];unfold v;ring
  have paid : v+j.s.high < u := by
    unfold v
    rify at wide aa uu high pos ⊢;linarith only [wide,aa,uu,high,pos]
  have history₀ : Survey j o v b :=
    fun i on => ⟨src.clear b bt ((le_self_add.trans src.paid).trans le_self_add) i on,floor.trans le_self_add,span.trans (add_le_add_left le_self_add _)⟩
  obtain ⟨base,old,role⟩ := sourceOfGap (Ridge.Sprout.funds j) history₀ first cost paid prev price
  have back : a+267*j.s.high < w := by
    unfold w
    rify at wide high ⊢;linarith only [wide,high]
  have near : w+oldLag j.s j.s.Q = u := by
    have eq : oldLag j.s j.s.Q = 533*M := by unfold oldLag M;ring
    rw [eq]
    unfold w
    rify at aa uu ⊢;linarith only [aa,uu]
  have paidRow : Survey j o a u :=
    fun i on => ⟨src.clear u (prev.le.trans bt) (pu.trans le_self_add) i on,floor,prev.le.trans span⟩
  refine ⟨a,w,_,⟨src.toReturnWindow,pa,floor,back,?_,?_,Cradle.Splice.dated j (Ridge.Sprout.funds j)
    paidRow base old back near,bt⟩,u,?_,prev,base,old,role,rfl⟩
  · rw [mul_assoc];change w+1033*M = b
    rw [aa];unfold w;ring
  · rw [mul_assoc];exact aa.trans (add_comm _ _)
  rw [mul_assoc];exact (add_comm _ _).trans uu.symm


end
end Gacs.Paper.Frontier.Cradle.Glass
