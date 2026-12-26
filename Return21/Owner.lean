module

public import Return21.Pin
public import Gacs.Paper.Frontier.DuetLatest
public import Gacs.Paper.Frontier.DuetGermFlip

/-! The earlier paid cover includes 600QH with no home member, late
enough to fund the whole physical execution on the next return.
Hence a remaining query in this case has a late last owner. -/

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


theorem EarlyWindow.restart {d : Time} (window : EarlyWindow j o d w v) :
    ReturnWindow j o w v := by
  refine ⟨?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (by norm_num : (1200:Time) ≤ 56000010) zero_le).trans
      (le_add_self.trans window.paid)
  · intro dye mark
    have site : 0 < j.s.Q := by have := (stages j.s).1;omega
    exact (mark 0 site).1.former
      (((window.warm w ⟨le_rfl,le_self_add⟩).1.cohort.2 0 site).2)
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

theorem EarlyCover.last_owner (cover : EarlyCover j o v) (row : cohort j.r j.h o v)
    (rest : ¬ FreshReturn j o v) : LateOwner j o v := by
  intro d w window
  obtain ⟨_,c,date,_,a,t,r,_,wa,stamp,early,lag,_,_,fee,vote⟩ := cover d w window
  let M := (j.s.Q:Time)*j.s.high
  let p := a+1200*M
  have high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have wide : 3*j.s.high ≤ M :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 3 ≤ j.s.Q by
      have := (stages j.s).1;omega)) zero_le
  have lead : a+j.s.high < p := by
    unfold p
    rify at high wide ⊢;linarith only [high,wide]
  have room : p+600*(j.s.Q:Time)*j.s.high ≤ r := by
    have eq : oldLag j.s j.s.Q = 533*M := by unfold oldLag M;ring
    rw [eq] at fee
    rw [mul_assoc] at stamp ⊢
    change c = a+2000000*M at stamp
    change a+1200*M+600*M ≤ r
    rify at wide high stamp fee lag ⊢
    linarith only [wide,high,stamp,fee,lag]
  have rv : r ≤ v := le_self_add.trans (fee.le.trans (early.le.trans date.2))
  have start : p ≤ v := le_self_add.trans (room.trans rv)
  have gap (X : ℤ) (q : Time) (lo : p ≤ q) (hi : q ≤ p+600*(j.s.Q:Time)*j.s.high)
      (active : belonging j.A o X q) : False := by
    obtain ⟨i,on,rfl⟩ := Splice.spot active
    exact ((vote i on).1.1 q (lead.trans_le lo) (hi.trans room)).1.former active.2
  have terminal := Ridge.Sprout.stamped row (show 0 < j.s.Q by have := (stages j.s).1;omega)
  obtain ⟨Y,n,st,finish,act⟩ := firstFrom terminal start (.inr gap)
  obtain ⟨X,b,last⟩ := latest terminal
  have paid : w+1200*(j.s.Q:Time)*j.s.high ≤ b := by
    rw [mul_assoc]
    exact (add_le_add_left wa.le _).trans (st.trans (last.2.2 Y n finish act))
  exact ⟨X,b,last,paid,le_of_not_gt (fun fast =>
    rest ⟨w,X,b,⟨window.restart,paid,last⟩,fast⟩)⟩

end
end Gacs.Paper.Frontier.Cradle.Glass

