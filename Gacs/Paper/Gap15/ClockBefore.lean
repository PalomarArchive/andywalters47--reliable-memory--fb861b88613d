module

public import Gacs.Paper.Gap15.ClockIssuer
public import Gacs.Paper.Gap15.ClockUnpin

/-! G · §16.4 → §20.2. Follow only events strictly before the last age. The earlier event used by a delay link is never older. Freshly animated arms use the same link price as other blocked calls. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


def beforeCut (o x : ℤ) (v : Time) :=
  resident j.r j.h o ⟨x,v⟩ ∧ (headAt j.r j.h ⟨x,v⟩).age.val < j.s.U-1 ∧
    calm (headAt j.r j.h ⟨x,v⟩)

theorem before_birth {o : ℤ}
    (prior : u < v) (date : v < u+j.s.high)
    (act : Control.Follows (j.inputAt x u) (j.data x v))
    (sleep : (j.data x u).kind = .latent) (now : j.beforeCut o x v)
    (out : (headAt j.r j.h ⟨x,v⟩).kind ≠ .member)
    (near : ∀ y, j.beforeCut o y u → Timed j.r j.h a ⟨y,u⟩ k d) :
    j.bank a k d x v := by
  obtain ⟨_,y,r,loc,same,rad,_⟩ := j.arm_issuer act sleep now.1 out now.2.1
  have path := near y ⟨r,same.symm ▸ now.2.1,.inl (same.symm ▸ now.2.2.resolve_right out)⟩
  have short : j.calls x v ≤ Seventeen.pause :=
    (first_phase act sleep now.1.1 now.1.2.1 out).1.le
  apply Timed.blocked path _ prior.le date short
  exact ⟨loc,.inl ⟨by unfold age; rw [same],rad⟩⟩

theorem before_charge {o : ℤ} {w : Time}
    (st : Seven.nextSwitch j.h x w v) (lag : v ≤ w+j.s.high)
    (early : w ≤ u) (prior : u < v) (date : v < u+j.s.high)
    (act : Control.Follows (j.inputAt x u) (j.data x v))
    (old : j.openWait x w v)
    (now : resident j.r j.h o ⟨x,v⟩)
    (own : resident j.r j.h o ⟨x,w⟩ → j.bank a k d x w)
    (near : ∀ y, j.beforeCut o y u → Timed j.r j.h a ⟨y,u⟩ k d) :
    j.bank a k d x v := by
  have eq := throughout j.ground.regular.right st early prior
  obtain ⟨head,count,ag,rad⟩ := j.data_eq eq k
  have valid : eligible (headAt j.r j.h ⟨x,u⟩)
      (noSplitWait (Control.cells (j.inputAt x u))) := by
    rw [head]
    exact ⟨old.1,old.2.1,old.2.2.1.imp_right (fun p => p u early prior),old.2.2.2⟩
  obtain ⟨home,stay,kind⟩ := j.running_step k act valid now
  have paid := own (by simpa only [resident,head] using home)
  have dist := stay.trans rad
  rcases kind with ⟨same,c⟩|⟨next,c⟩|⟨same,c,y,place,line⟩
  · exact Reserved.count paid rfl (same.trans ag) dist st.1.le lag (c.trans_eq count)
  · rw [ag] at next
    exact Reserved.tick paid rfl next dist st.1 lag (march_range _).1 c
      (fun _ => throughout j.ground.regular.right st)
  have high : (headAt j.r j.h ⟨y,u⟩).age.val < j.s.U - 1 := by
    apply lt_of_le_of_lt _ valid.2.2.2.1
    rcases line.2 with ⟨e,_⟩|⟨e,_⟩ <;> unfold age at e <;> omega
  have path := near _ ⟨place,high,j.calm_link place valid.2.2.2 line⟩
  apply Timed.blocked path _ prior.le date c
  unfold DelayLink at line ⊢
  rw [same,stay]
  exact line


end Stage

end
end Gacs.Paper.Frontier
