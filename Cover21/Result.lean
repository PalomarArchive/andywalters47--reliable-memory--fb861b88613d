module

public import Cover21.Conversion
public import Cover21.Delay

/-! §20.3. Give the original impression query the exact physical voting
date, without postulating a capture or a lower clear band. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Seventeen.Locus
open Gacs.Paper.Uniform
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 6000

variable {g : Goal} {j : MachineStage g} {o : ℤ} {d w v c : Time}

theorem EarlyWindow.dated (window : EarlyWindow j o d w v)
    (date : c ∈ Set.Ioc w v) (conv : j.physicalConversion o c) :
    DatedCover j o d w v := by
  obtain ⟨i,on,t,early,lag,read⟩ := window.read date conv
  have long := window.delay date on early lag read
  obtain ⟨a,eq⟩ := exists_add_of_le (le_add_self.trans long.le)
  have stamp : c = a+2000000*(j.s.Q:Time)*j.s.high := eq.trans (add_comm _ _)
  have wa := lt_of_add_lt_add_right (long.trans_eq stamp)
  have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have wide : j.s.high ≤ (j.s.Q:Time)*j.s.high :=
    le_mul_of_one_le_left zero_le (by exact_mod_cast (show 1 ≤ j.s.Q by
      have := (stages j.s).1;omega))
  have room : a+267*j.s.high+oldLag j.s j.s.Q < t := by
    unfold oldLag
    rw [mul_assoc] at stamp
    rw [show (j.s.Q:Time)*(533*j.s.high)=533*((j.s.Q:Time)*j.s.high) by ring]
    rify at pos wide stamp lag ⊢
    linarith only [pos,wide,stamp,lag]
  let r := t-oldLag j.s j.s.Q
  have fee : r+oldLag j.s j.s.Q = t := tsub_add_cancel_of_le (le_add_self.trans room.le)
  have past := lt_of_add_lt_add_right (room.trans_eq fee.symm)
  have span : t ≤ a+reachSpan j.s := by
    apply early.le.trans
    rw [stamp,reachSpan]
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) zero_le) zero_le) _
  have floor : 2*j.s.high ≤ a :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 4) zero_le).trans
      (window.ready.trans wa.le)
  have surv : Splice.Survey j o a t :=
    fun k site => ⟨window.deep (date.1.trans lag) (early.le.trans date.2) k site,floor,span⟩
  have fund : funded j.s := affordable (le_trans (by decide) (Assembly.receiver.room g))
  have old : Mature (atCell j.A ⟨Nineteen.place j.s o i,t⟩) (768*j.s.Q) :=
    ⟨read.stock.live,read.stock.former,
     read.stock.age.trans (Nat.add_le_add_left (Nat.zero_le _) _)⟩
  exact ⟨window,c,date,conv,a,t,r,_,wa,stamp,early,lag,read,past,fee,
    Splice.dated j fund surv read.base old past fee⟩

theorem early_cover : EarlyCoverGoal := by
  intro g j init seen e d w window
  obtain ⟨c,date,conv⟩ := EarlyWindow.conversion init seen e window
  exact window.dated date conv

theorem restore_renewal : CoverRest → RenewalRest := by
  intro rest g j init seen e ordinary dry renewed
  exact rest g j init seen e ordinary dry renewed (early_cover g j init seen e)

theorem cover_result : CoverGoal := ⟨early_cover,restore_renewal⟩

#check early_cover
#check restore_renewal
#print axioms EarlyWindow.high
#print axioms EarlyWindow.conversion
#print axioms EarlyWindow.read
#print axioms EarlyWindow.delay
#print axioms EarlyWindow.dated
#print axioms early_cover
#print axioms restore_renewal
#print axioms cover_result

end
end Gacs.Paper.Frontier.Cradle.Glass
