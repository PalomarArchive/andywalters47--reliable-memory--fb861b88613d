module

public import Spent21.Pin
public import Return21.Owner
public import Return21.Surveys

/-! A late home nonmember gives a later empty interval of width 600QH.
The last return after this interval has enough prior time for the physical
source argument, regardless of the earlier damaged history. -/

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


variable {d : Time}

theorem BrokenRow.window (window : BrokenRow j o d w v) : ReturnWindow j o w v := by
  refine ⟨?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (by norm_num : (1200:Time) ≤ 56000010) zero_le).trans
      (le_add_self.trans window.paid)
  · exact window.absent
  intro q done after i site z near u date past
  have paid : d+attribSpan j.s+2*j.s.high ≤ w :=
    (add_le_add_right (mul_le_mul_of_nonneg_right
      (by norm_num : (2:Time) ≤ 56000010) zero_le) _).trans window.paid
  have prior : d+attribSpan j.s ≤ q := le_of_add_le_add_right (paid.trans after)
  have inside : z ∈ Ten.I j.s.next.B o false :=
    protected_pitch site (by rw [sub_self,abs_zero];exact_mod_cast (limits j.s).2.1) near
  apply window.dry z _ u ((lt_of_add_lt_add_right (prior.trans_lt past)).trans_le le_self_add)
    (date.trans (add_le_add_left done _))
  rw [Ten.in_I] at inside
  simp only [Bool.false_eq_true,ite_false] at inside
  unfold Stage.reach
  omega

theorem BrokenRow.source (window : BrokenRow j o d p t)
    (row : cohort j.r j.h o t)
    (early : p+2400*(j.s.Q:Time)*j.s.high ≤ v) (done : v ≤ t)
    (base : Twelve.colony X (atCell j.A ⟨X,v⟩).toHead = o)
    (old : Mature (atCell j.A ⟨X,v⟩) (15000000*j.s.Q)) :
    ∃ x b, FreshSource j o p x b t := by
  have terminal := Sprout.stamped row (show 0 < j.s.Q by have := (stages j.s).1;omega)
  have pv : p ≤ v := le_self_add.trans early
  let M := (j.s.Q:Time)*j.s.high
  have high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have qsize := (stages j.s).1
  have wide : 3*j.s.high ≤ M :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 3 ≤ j.s.Q by omega)) zero_le
  rw [mul_assoc] at early
  change p+2400*M ≤ v at early
  obtain ⟨a,aa⟩ := exists_add_of_le (show 1190*M ≤ v by
    rify at early high wide ⊢;linarith only [early,high,wide,NNReal.coe_nonneg p])
  let w := a+2*j.s.high
  let u := w+600*M
  have floor : 2*j.s.high ≤ a := by
    rify at early high wide aa ⊢;linarith only [early,high,wide,aa,NNReal.coe_nonneg p]
  have span : v ≤ a+reachSpan j.s := by
    unfold reachSpan
    rw [mul_assoc]
    change v ≤ a+10000000*M
    rify at aa high wide ⊢;linarith only [aa,high,wide]
  have pw : p+1200*M ≤ w := by
    unfold w
    rify at aa early wide high ⊢;linarith only [aa,early,wide,high]
  have sw : a+j.s.high < w := by
    unfold w
    rify at high ⊢;linarith only [high]
  have pay : u+oldLag j.s j.s.Q ≤ v := by
    have eq : oldLag j.s j.s.Q = 533*M := by unfold oldLag M;ring
    rw [eq]
    unfold u w
    rify at wide high aa ⊢;linarith only [wide,high,aa]
  have endAt : w ≤ t := le_self_add.trans ((le_self_add.trans pay).trans done)
  have scan : Survey j o a v := fun i site => ⟨window.window.clear _ done (pv.trans le_self_add) i site,floor,span⟩
  have sheet := oldSurvey j (Ridge.Sprout.funds j) scan base old le_rfl (sw.trans_le le_self_add) pay
  have gap (X : ℤ) (q : Time) (lo : w ≤ q) (hi : q ≤ w+600*(j.s.Q:Time)*j.s.high)
      (active : belonging j.A o X q) : False := by
    obtain ⟨i,on,rfl⟩ := Cradle.Splice.spot active
    rw [mul_assoc] at hi
    exact ((sheet i on).1 _ (sw.trans_le lo) hi).1.former active.2
  obtain ⟨Y,n,st,finish,act⟩ := firstFrom terminal endAt (.inr gap)
  obtain ⟨x,b,last⟩ := latest terminal
  refine ⟨x,b,window.window,?_,last⟩
  rw [mul_assoc]
  exact pw.trans (st.trans (last.2.2 Y n finish act))

theorem SpentAfter.noEarly (spent : SpentAfter j o v) (cover : EarlyCover j o v) :
    NoEarly j o v := by
  intro d w window
  obtain ⟨_,c,date,_,a,t,_,x,wa,stamp,early,lag,read,_⟩ := cover d w window
  have wide : j.s.high ≤ (j.s.Q:Time)*j.s.high :=
    le_mul_of_one_le_left zero_le (by exact_mod_cast (show 1 ≤ j.s.Q by
      have := (stages j.s).1;omega))
  have late : w+2400*(j.s.Q:Time)*j.s.high ≤ t := by
    rw [mul_assoc] at stamp ⊢
    rify at wide wa stamp lag ⊢
    linarith only [wide,wa,stamp,lag,NNReal.coe_nonneg j.s.high]
  exact spent d w ⟨window.dry,window.paid,window.restart.absent⟩ t
    ⟨late,early.le.trans date.2⟩ x read.base
    ⟨read.stock.live,read.stock.former,
      read.stock.age.trans (Nat.add_le_add_left (Nat.zero_le _) _)⟩

end
end Gacs.Paper.Frontier.Cradle.Glass

