module

public import Gacs.Paper.Gap15.RimYoung
public import Gacs.Paper.S19.AnchorCost
public import Gacs.Paper.S19.Continuity

/-! §19.5. When an overwrite threatens, the direct observation supplies both a high anchor and the first settled candidate after it. No wide arm estimate is used. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

namespace WindowCost
open FinishSpan
variable {j : Stage p e}
namespace LiveWindow
variable (h : LiveWindow j o a b t k)
theorem stamp (ready : Nineteen.reserve j.s j.L j.h o t) (m : members j.r j.h o t) :
    ∃ z ≤ t, t < z+j.s.high ∧ candidate j.r j.h o z ∧ members j.r j.h o z ∧
      ∀ c ∈ Set.Icc z t, stateRow j.r j.h o c (j.s.Q/2) = stateRow j.r j.h o t (j.s.Q/2) := by
  obtain ⟨z,zt,event,held⟩ := finalStamp (s:=j.s) (L:=j.L) j.ground.regular o t
  have q := (stages j.s).1
  have pos : 0 < j.s.Q := by omega
  have on : j.L.L.present (j.h o t) := by
    simpa only [Nineteen.place,Nat.cast_zero,zero_mul,add_zero] using! (m.2.2 _ pos).1
  have paid := ready.recent (M:=j.M) rfl rfl rfl j.ground.tests on (b:=z) (by
    simpa only [Nineteen.place,Nat.cast_zero,zero_mul,add_zero] using! held 0 pos)
  have old := hold_members m (fun i l => held i l z le_rfl zt)
  exact ⟨z,zt,paid,⟨event,ready.unhurt_before paid zt,old.cohort⟩,old,
    fun c g => congrArg j.r.state (held (j.s.Q/2) (by omega) c g.1 g.2)⟩


include h
theorem earlierCapture (room : 400000000 ≤ j.s.plan.R)
    (lower : u+j.s.next.low ≤ b) (upper : t ≤ u+2*j.s.next.high)
    (clean : ∀ v ∈ Set.Icc b t, Nineteen.reserve j.s j.L j.h o v)
    (alarm : Alarm j o b t) :
    ∃ c ∈ Set.Ioo b t, captures j.r j.h o c := by
  obtain ⟨v,dv,mv,high,old⟩ := h.firstReset alarm
  obtain ⟨w,dw,all,i,on,zero⟩ := h.lastReset alarm
  have lag := h.lag room alarm dw on zero
  have four := lifted room lag
  have fresh := h.firstFour room dw four.le all on zero
  have vw : v < w := by
    by_contra! le
    exact old i on (all v ⟨le,dv.2⟩ i on)
  obtain ⟨z,zv,edge,recorded,mz,center⟩ := stamp (clean v dv) mv
  have hz : highRow j.r j.h o z := by
    change 4*j.s.U ≤ 4*(stateRow j.r j.h o z (j.s.Q/2)).age.val + 3*j.s.Q
    rw [center _ ⟨le_rfl,zv⟩]
    exact high
  obtain ⟨r,rw,wr,out,_,_⟩ := stamp (clean _ ⟨dw.1.trans le_self_add,four.le⟩)
    (fresh _ ⟨le_self_add,le_rfl⟩).1
  have pay : w+settleSpan j.s < r := by
    apply lt_of_add_lt_add_right (show w+settleSpan j.s+j.s.high < r+j.s.high from ?_)
    refine lt_of_le_of_lt ?_ wr
    rw [add_assoc]
    refine add_le_add le_rfl ((add_le_add_left (settle_cap j.s) _).trans ?_)
    rw [←add_one_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have order := zv.trans (vw.le.trans (le_self_add.trans pay.le))
  have fit : patient j.r j.h o r := by
    intro y yr ry
    exact fresh y ⟨le_of_add_le_add_right (pay.le.trans ry),yr.trans rw⟩
  have horizon := anchored room lower upper (dv.1.trans_lt edge) lag
  obtain ⟨c,zc,cr,word,_⟩ := first_packet j.gridline recorded (.inr ⟨mz,hz⟩)
    order (rw.trans horizon) out fit
  have later : v < c := by
    by_contra! early
    apply word.2.1.now.2.not_high
    change 4*j.s.U ≤ 4*(stateRow j.r j.h o c (j.s.Q/2)).age.val + 3*j.s.Q
    rw [center _ ⟨zc,early⟩]
    exact high
  exact ⟨c,⟨dv.1.trans_lt later,cr.trans_lt (rw.trans_lt four)⟩,word⟩

end LiveWindow
end WindowCost

end Stage

end
end Gacs.Paper.Frontier

