module

public import Gacs.Paper.Frontier.ReceiptCoilLateBirth

/-! §16.4. Inward support on every active extension except the first address outside each end of the body. Handle those two exceptions by actual birth histories. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {e : ℝ} {j : Stage p e}
  {o x y : ℤ} {a b t u v w : Time} {i k n : ℕ}
set_option maxHeartbeats 800000

theorem lipParent (j : Stage p e) (now : j.thin o x v n)
    (cap : ∀ d, x ≠ lip j.s o d) :
    ∃ b g, (headAt j.r j.h ⟨x,v⟩).kind = Fourteen.ext g (!b) ∧
      ¬protectedNow (headAt j.r j.h ⟨x,v⟩) b := by
  obtain ⟨⟨live,ng,nowLocation⟩,outside,_⟩ := now
  have ex : ∃ b g, (headAt j.r j.h ⟨x,v⟩).kind = Fourteen.ext g (!b) := by
    cases k : (headAt j.r j.h ⟨x,v⟩).kind with
    | channel d => exact ⟨!d,false,by simp [Fourteen.ext]⟩
    | growth d => exact ⟨!d,true,by simp [Fourteen.ext]⟩
    | _ => simp [k,Kind.live] at live ng outside
  obtain ⟨b,g,ext⟩ := ex
  refine ⟨b,g,ext,?_⟩
  rintro (m|⟨r,_⟩|⟨_,_,ended⟩|m)
  · exact outside m.1
  · cases b <;> cases g <;> simp [Kind.extension,ext,Fourteen.ext] at r
  · apply cap (!b)
    have h := lip_end ext (j.legal_read x v) ended
    have whereAt : x = o+(headAt j.r j.h ⟨x,v⟩).addr.val*j.s.B := nowLocation
    exact whereAt.trans (by rw [h]; rfl)
  exact ng m.1

theorem lipRead (j : Stage p e) (now : j.thin o x t n)
    (cap : n < j.s.U-1) (apart : ∀ d, x ≠ lip j.s o d) (pos : j.armStart o t)
    (off : ¬purgeAt (neighborsAt j.A x t) (j.A.F (j.A.h x t)).depth) :
    ∃ y, resident j.r j.h o ⟨y,t⟩ ∧
      |y-x| = (j.s.B:ℤ) ∧ radius j.r j.h ⟨y,t⟩+1 = radius j.r j.h ⟨x,t⟩ ∧
      (headAt j.r j.h ⟨y,t⟩).age.val ≤ n+1 := by
  obtain ⟨b,g,kind,no⟩ := j.lipParent now apart
  have touch : supportsAt (neighborsAt j.A x t) b := by
    by_contra h
    exact off ⟨b,⟨now.1.1,h,no⟩,.inr (.inl now.2.1)⟩
  let y := Gap15.near j.A x b
  have kin : siblings (headAt j.r j.h ⟨x,t⟩) (headAt j.r j.h ⟨y,t⟩) b :=
    (Locus.contact touch).1
  have young : (headAt j.r j.h ⟨x,t⟩).age.val < j.s.U-1 := now.2.2.trans_lt cap
  have positive : 0 < (headAt j.r j.h ⟨x,t⟩).age.val :=
    pos _ now.1.1 now.1.2.1 now.1.2.2 now.2.1
  have sib := kin.2.2.1.resolve_right (fun c => by
    rcases c.crossing with h|h
    · exact positive.ne' h.2.1
    exact young.ne h.2.2)
  refine ⟨y,⟨kin.2.1,mt sib.2.2.1.mpr now.1.2.1,?_⟩,
    ?_,parent_radius kind (j.legal_read x t) sib.2.1,?_⟩
  · change Ten.shift x b j.s.B = _
    rw [sib.2.1,add_mul,← add_assoc,← show x = _ from now.1.2.2]
    cases b <;> simp [Ten.shift,sign,sub_eq_add_neg]
  · change |Ten.shift x b j.s.B-x| = _
    cases b <;> simp [Ten.shift]
  have z := now.2.2
  rcases sib.1 with ⟨_,p⟩|⟨_,p⟩ <;> unfold Thirteen.layer at p <;> omega

end
end Gacs.Paper.Frontier.Stage
