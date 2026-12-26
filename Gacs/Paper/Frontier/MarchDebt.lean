module

public import Gacs.Paper.Gap15.ClockPriorRun
public import Gacs.Paper.Gap15.ClockBodyBound
public import Gacs.Paper.Gap15.ClockSweep

/-! §16.4 → §18.1. Maintain a relative bound on the work
remaining, even while a clock is still zero. A newly installed
outer arm pays from the issuer's radius. Ordinary waits use the
actual sibling read, with the old half-period retry. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {e : ℝ} {j : Stage p e}
  {o x y : ℤ} {a b t u v w : Time} {i k n : ℕ}
set_option maxHeartbeats 800000

theorem relativeCost (s : j.EarlyStrip o a b i)
    (late : EarlyStrip.margin j a < v) (hi : v ≤ b) (stamp : switch j.h x w)
    (st : Seven.nextSwitch j.h x w v) (lag : v ≤ w+j.s.high)
    (early : w ≤ u) (prior : u < v) (near : v ≤ u+j.s.high)
    (act : Control.Follows (j.inputAt x u) (j.data x v))
    (now : j.beforeCut o x v)
    (own : j.beforeCut o x w → balance j.r j.h t ⟨x,w⟩ (j.calls x w))
    (read : ∀ y, j.beforeCut o y u → balance j.r j.h t ⟨y,u⟩ 0) :
    balance j.r j.h t ⟨x,v⟩ (j.calls x v) := by
  have eq := throughout j.ground.regular.right st early prior
  rcases s.ordinary_or_birth late hi now stamp st with old|⟨wet,out⟩
  · obtain ⟨head,count,ag,rad⟩ := j.data_eq eq 0
    have valid : eligible (headAt j.r j.h ⟨x,u⟩)
        (noSplitWait (Control.cells (j.inputAt x u))) := by
      rw [head]
      exact ⟨old.1,old.2.1,old.2.2.1.imp_right (fun p => p u early prior),old.2.2.2⟩
    obtain ⟨home,stay,kind⟩ := j.running_step 0 act valid now.1
    have paid := own ⟨by simpa only [resident,head] using home,old.2.2.2⟩
    have dist := stay.trans rad
    rcases kind with ⟨same,c⟩|⟨next,c⟩|⟨same,c,y,place,line⟩
    · exact paid.count lag (same.trans ag) dist (c.trans_eq count)
    · rw [ag] at next
      exact paid.tick lag (march_range _).1 next dist c
    have high : (headAt j.r j.h ⟨y,u⟩).age.val < j.s.U - 1 := by
      apply lt_of_le_of_lt _ valid.2.2.2.1
      rcases line.2 with ⟨e,_⟩|⟨e,_⟩ <;> unfold age at e <;> omega
    refine (read y ⟨place,high,j.calm_link place valid.2.2.2 line⟩).blocked near ?_ (j.inside_radius now.1) c
    unfold DelayLink at line ⊢
    rw [same,stay]
    exact line
  have sleep : (j.data x u).kind = .latent := by
    change j.h x u = j.h x w at eq
    unfold data
    rw [eq]
    exact wet
  obtain ⟨_,y,r,loc,same,rad,_⟩ := j.arm_issuer act sleep now.1 out now.2.1
  exact (read y ⟨r,same.symm ▸ now.2.1,.inl (same.symm ▸ now.2.2.resolve_right out)⟩).blocked near
    ⟨loc,.inl ⟨by unfold age;rw [same],rad⟩⟩ (j.inside_radius now.1)
    (first_phase act sleep now.1.1 now.1.2.1 out).1.le

end
end Gacs.Paper.Frontier.Stage
