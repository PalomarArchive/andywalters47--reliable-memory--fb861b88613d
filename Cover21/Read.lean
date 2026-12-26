module

public import Cover21.Pin
public import Gacs.Paper.Frontier.CradleDated

/-! §14 and §19.12. Pay for every pitch directly from the lower band.
At a real conversion, observation yields its actual previous read.
The live change of kind must be a surviving Finish. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Seventeen.Locus
open Gacs.Paper.Uniform
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 6000

variable {g : Goal} {j : MachineStage g} {o : ℤ} {d w v c t : Time}

namespace EarlyWindow
variable (window : EarlyWindow j o d w v)
include window

theorem ready : 4*j.s.high ≤ w :=
  (mul_le_mul_of_nonneg_right (by norm_num : (4:Time) ≤ 56000010) zero_le).trans
    (le_add_self.trans window.paid)

theorem deep (recent : w < t+j.s.high) (done : t ≤ v)
    (i : ℕ) (site : i < j.s.Q) :
    deepPast j.s j.L j.h (Nineteen.place j.s o i) t := by
  have paid : d+attribSpan j.s+j.s.high ≤ w :=
    (add_le_add_right (le_mul_of_one_le_left zero_le
      (by norm_num : (1:Time) ≤ 56000010)) _).trans window.paid
  have prior : d+attribSpan j.s < t := lt_of_add_lt_add_right (paid.trans_lt recent)
  intro z near u date past
  have inside : z ∈ Ten.I j.s.next.B o false :=
    protected_pitch site (by rw [sub_self,abs_zero];exact_mod_cast (limits j.s).2.1) near
  apply window.dry z _ u ((lt_of_add_lt_add_right (prior.trans past)).trans_le le_self_add)
    (date.trans (add_le_add_left done _))
  rw [Ten.in_I] at inside
  simp only [Bool.false_eq_true,ite_false] at inside
  unfold Stage.reach
  omega

theorem read (date : c ∈ Set.Ioc w v) (conv : j.physicalConversion o c) :
    ∃ i < j.s.Q, ∃ t, t < c ∧ c < t+j.s.high ∧
      TerminalRead j o (Nineteen.place j.s o i) t c := by
  obtain ⟨i,on,p,sw,step,mem,live,other⟩ := conv
  let x := Nineteen.place j.s o i
  have active : (atCell j.A ⟨x,c⟩).kind.live := by rw [mem.2];trivial
  have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have floor : 2*j.s.high ≤ c :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 4) zero_le).trans
      (window.ready.trans date.1.le)
  have guard := strip_test (r:=j.r) (c:=j.c) (M:=j.M) (site:=x) (y:=x)
    rfl rfl rfl (window.deep (date.1.trans_le le_self_add) date.2 i on) floor
    le_self_add (by simp [x]) (by simp) (lt_add_of_pos_right _ pos) le_rfl
  have old : j.M.L.present (j.h x p) := (j.ground.letters _ live).1
  obtain ⟨t,pt,lag,soon,eq,call⟩ := observation j.ground.tests j.ground.regular.right
    j.ground.regular.finite sw step old guard.2
  have tc := (lt_add_of_pos_right t (quarter_pos j.s)).trans_le lag
  have same : atCell j.A ⟨x,t⟩ = atCell j.A ⟨x,p⟩ := congrArg (fun z => (j.A.F z).toCell) eq
  have prior : (atCell j.A ⟨x,t⟩).kind.live := by rw [same];exact live
  have no : (atCell j.A ⟨x,t⟩).kind ≠ .member := by rw [same];exact other
  have f : funded j.s := affordable (le_trans (by decide) (Assembly.receiver.room g))
  have motion := (j.table f).switch _ _ (Table.vertical call prior active)
  have finish := motion.resolve_left (fun stay => no (stay.1.trans mem.2))
  change liveFinish (atCell j.A ⟨x,t⟩) (atCell j.A ⟨x,c⟩) at finish
  obtain ⟨age,_,addr,_⟩ := finish_survives finish active
  refine ⟨i,on,t,tc,soon,⟨p,sw,step,pt,eq⟩,lag,call,mem,?_,prior,no,age.ge⟩
  change Twelve.colony x (atCell j.A ⟨x,t⟩).toHead = o
  unfold Twelve.colony
  rw [← addr]
  exact mem.1

end EarlyWindow
end
end Gacs.Paper.Frontier.Cradle.Glass
