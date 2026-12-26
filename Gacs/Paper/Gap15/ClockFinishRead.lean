module

public import Gacs.Paper.Gap15.ClockFinishView
public import Gacs.Paper.S19.FirstPacket

/-! G · §16.4 → §20.2. A full old row and a last all-young row supply a genuine capture within the charged terminal interval. This uses real lower switches and allows a failed content check. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}


namespace FinishSpan
variable {j : Stage p e} (fs : j.FinishSpan o a b k)

include fs


omit fs in
/-- The longer settling wait still costs far less than one work period. -/
theorem wait_price {q m h e : ℕ} (one : 1 ≤ q) (pay : 10000000000000000*q ≤ m)
    (p : h = e+m) : 1+(2000000000000*q+1000000000008) ≤ h := by omega

set_option exponentiation.threshold 6000 in
set_option maxRecDepth 4000 in
theorem allowance (near : b < w+j.s.high) : splitEnd j.s b ≤ w+j.s.next.high := by
  have q := fs.width
  have pay := Nat.mul_le_mul_right j.s.Q
    ((by decide : 10000000000000000 ≤ Lift21.wideEnough).trans fs.room)
  have p := (period_factors j.s.plan.large j.s.n).2
  change _ = _ + j.s.plan.R*j.s.Q at p
  have price : 1+(splitSpan j.s+1000000000008) ≤ hiFactor j.s.plan.R j.s.n := by
    have wide := (stages j.s).1
    have some : 1 ≤ j.s.Q := by omega
    exact wait_price some pay p
  unfold splitEnd
  apply le_trans (add_le_add_left near.le _)
  rw [add_assoc,←one_add_mul]
  change _ ≤ w+↑(Eleven.upper j.s.plan.R (j.s.n+1))
  rw [Eleven.upper,mul_comm (Eleven.upper j.s.plan.R j.s.n),Nat.cast_mul]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ zero_le
  exact_mod_cast price

theorem capture :
    ∃ z c, b < z+j.s.high ∧ z < c ∧ c ≤ splitEnd j.s b ∧
      candidate j.r j.h o z ∧ highRow j.r j.h o z ∧ captures j.r j.h o c := by
  obtain ⟨u,bu,ub,before,high,old⟩ := fs.terminal
  obtain ⟨v,bv,vb,new,low⟩ := fs.juvenile
  have hi := (by_cut j.s b).2
  have uu := ub.trans (le_self_add.trans hi)
  have vv := (add_le_add_left vb _).trans hi
  have lt : u < v := by
    by_contra! le
    have on := fs.width
    exact old 0 (by omega) (new u ⟨le,uu⟩ 0 (by omega))
  obtain ⟨z,zu,edge,recorded,mz,center⟩ := fs.stamp bu uu before
  have hz : highRow j.r j.h o z := by
    change 4*j.s.U ≤ 4*(stateRow j.r j.h o z (j.s.Q/2)).age.val + 3*j.s.Q
    rw [center]
    exact high
  obtain ⟨t,tv,vt,out,_,_⟩ := fs.stamp (bv.trans le_self_add) vv (low _ ⟨le_self_add,le_rfl⟩).1
  have pay : v+settleSpan j.s < t := by
    apply lt_of_add_lt_add_right (show v+settleSpan j.s+j.s.high < t+j.s.high from ?_)
    refine lt_of_le_of_lt ?_ vt
    rw [add_assoc]
    refine add_le_add le_rfl ((add_le_add_left (settle_cap j.s) _).trans ?_)
    rw [←add_one_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have order := zu.trans (lt.le.trans (le_self_add.trans pay.le))
  have fit : patient j.r j.h o t := by
    intro w wt tw
    exact low w ⟨le_of_add_le_add_right (pay.le.trans tw),wt.trans tv⟩
  have near := bu.trans_lt edge
  obtain ⟨c,zc,ct,word,_⟩ := first_packet j.gridline recorded (.inr ⟨mz,hz⟩) order
    (tv.trans (vv.trans (fs.allowance near))) out fit
  have strict := zc.lt_of_ne (fun eq => word.2.1.now.2.not_high (eq ▸ hz))
  exact ⟨z,c,near,strict,ct.trans (tv.trans vv),recorded,hz,word⟩

end FinishSpan


end Stage

end
end Gacs.Paper.Frontier
