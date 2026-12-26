module

public import Gacs.Paper.Frontier.ReceiptCoilLateBound

/-! §16.4. Restrict MarchDebt to the set closed under real sibling and birth dependencies. The counter charges are unchanged. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {e : ℝ} {j : Stage p e}
  {o x y : ℤ} {a b t u v w : Time} {i k n : ℕ}
set_option maxHeartbeats 800000

def readsWithin (j : Stage p e) (o : ℤ) (a b : Time) (F : ℤ → Prop) :=
  ∀ x v y u, a ≤ u → u ≤ v → v ≤ b → F x →
  resident j.r j.h o ⟨x,v⟩ → resident j.r j.h o ⟨y,u⟩ →
  |y-x| = (j.s.B:ℤ) →
  (headAt j.r j.h ⟨x,v⟩).age.val ≤ (headAt j.r j.h ⟨y,u⟩).age.val+1 → F y

theorem SpanRear.marches {l h : Time} (r : SpanRear j o a b i n w k l h) :
    j.readsWithin o (depthTime j.s l (2*j.s.Q)) h (j.kept o k l) := by
  intro x v y u lo uv last home now next loc age
  by_contra notKept
  obtain ⟨inner,d,eq,thin⟩ := leaves_kept now next loc home notKept
  have lu : l ≤ u := le_self_add.trans (le_self_add.trans (le_self_add.trans lo))
  have out : j.thin o y u k := by
    subst y
    exact r.closed (r.lag.trans lu) (uv.trans last) r.last (r.steady d thin)
  have wv : w ≤ v := le_self_add.trans (r.lag.trans (lu.trans uv))
  exact (r.lower wv (last.trans r.last) now inner).not_ge
    (age.trans (Nat.succ_le_succ out.2.2))

theorem subsetCost {F : ℤ → Prop} (staysIn : j.readsWithin o a b F) (keep : F x)
    (s : j.EarlyStrip o a b i)
    (late : EarlyStrip.margin j a < v) (hi : v ≤ b) (stamp : switch j.h x w)
    (st : Seven.nextSwitch j.h x w v) (lag : v ≤ w+j.s.high)
    (start : a ≤ u) (early : w ≤ u) (prior : u < v) (near : v ≤ u+j.s.high)
    (act : Control.Follows (j.inputAt x u) (j.data x v))
    (now : j.beforeCut o x v)
    (own : j.beforeCut o x w → balance j.r j.h t ⟨x,w⟩ (j.calls x w))
    (read : ∀ y, F y → j.beforeCut o y u → balance j.r j.h t ⟨y,u⟩ 0) :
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
    have single : F y := by
      apply staysIn x v y u start prior.le hi keep now.1 place line.1
      unfold age at same
      rcases line.2 with ⟨e,_⟩|⟨e,_⟩ <;> unfold age at e <;> omega
    refine (read y single ⟨place,high,j.calm_link place valid.2.2.2 line⟩).blocked near ?_ (j.inside_radius now.1) c
    unfold DelayLink at line ⊢
    rw [same,stay]
    exact line
  have sleep : (j.data x u).kind = .latent := by
    change j.h x u = j.h x w at eq
    unfold data
    rw [eq]
    exact wet
  obtain ⟨_,y,r,loc,same,rad,_⟩ := j.arm_issuer act sleep now.1 out now.2.1
  have one : F y := by
    apply staysIn x v y u start prior.le hi keep now.1 r loc
    rw [same]
    exact Nat.le_succ _
  exact (read y one ⟨r,same.symm ▸ now.2.1,.inl (same.symm ▸ now.2.2.resolve_right out)⟩).blocked near
    ⟨loc,.inl ⟨by unfold age;rw [same],rad⟩⟩ (j.inside_radius now.1)
    (first_phase act sleep now.1.1 now.1.2.1 out).1.le

end
end Gacs.Paper.Frontier.Stage

