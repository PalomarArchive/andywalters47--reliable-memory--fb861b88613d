module

public import Dry21.Arm
public import Gacs.Paper.Gap15.ClockInwardBody

/-! §16.4. Carry both bounds through actual siblings and activations. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1100000

variable {s : Level} {a b t u v w : Time} {o x y : ℤ} {n k m l : ℕ}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)

theorem inward_paid (f : Gap15.funded j.s) (now : j.oldArm o x a t n (k+1))
    (cap : n ≤ Gap15.stopAt j.s) (pos : j.armStart o t)
    (off : ¬purgeAt (neighborsAt j.A x t) (j.A.F (j.A.h x t)).depth)
    (rad : radius j.r j.h ⟨x,t⟩ = m) (ht : t ∈ Set.Icc u b) :
    j.innerWitness o a u b n k m := by
  obtain ⟨b,g,kind,no⟩ := j.thin_parent now.1 cap
  have touch : supportsAt (neighborsAt j.A x t) b := by
    by_contra h
    exact off ⟨b,⟨now.1.1.1,h,no⟩,.inr (.inl now.1.2.1)⟩
  let y := Gap15.near j.A x b
  have kin : siblings (headAt j.r j.h ⟨x,t⟩) (headAt j.r j.h ⟨y,t⟩) b :=
    (Locus.contact touch).1
  have early := now.1.2.2.trans cap
  have h := f.cover
  have young : (headAt j.r j.h ⟨x,t⟩).age.val < j.s.U-1 := by omega
  have positive : 0 < (headAt j.r j.h ⟨x,t⟩).age.val :=
    pos _ now.1.1.1 now.1.1.2.1 now.1.1.2.2 now.1.2.1
  have sib := kin.2.2.1.resolve_right (fun c => by
    rcases c.crossing with h|h
    · exact positive.ne' h.2.1
    exact young.ne h.2.2)
  refine ⟨t,ht,y,⟨kin.2.1,mt sib.2.2.1.mpr now.1.1.2.1,?_⟩,
    parent_radius kind (j.legal_read x t) sib.2.1 |>.trans rad,?_,now.2.weaken le_rfl ?_⟩
  · change Ten.shift x b j.s.B = _
    rw [sib.2.1,add_mul,← add_assoc,← show x = _ from now.1.1.2.2]
    cases b <;> simp [Ten.shift,sign,sub_eq_add_neg]
  all_goals
    have z := now.1.2.2
    rcases sib.1 with ⟨_,p⟩|⟨_,p⟩ <;> unfold Thirteen.layer at p <;> omega


theorem inward_price (f : Gap15.funded j.s) (dry : j.clearBand o a b)
    (now : j.oldArm o x a v n k) (cap : n ≤ Gap15.stopAt j.s)
    (lo : paidPitch j.s (a+2*j.s.high) j.s.Q ≤ u) (hi : v ≤ b)
    (time : u+267*j.s.high ≤ v) :
    j.innerWitness o a u b n k (radius j.r j.h ⟨x,v⟩) := by
  have old : a+2*j.s.high ≤ u := le_self_add.trans lo
  by_contra no
  have live : ∀ t ∈ Set.Icc (u+j.s.high) v, j.oldArm o x a t n (k+1) := by
    intro t ht
    obtain ⟨w,wv,stamp,eq,last⟩ := Thirteen.latest j.ground.regular.right j.ground.regular.finite x v
    rcases le_or_gt w t with wt|tw
    · have same : j.h x t = j.h x v := by
        by_contra bad
        obtain ⟨z,l,r,h⟩ := change_between j.ground.regular.right ht.2 (Ne.symm bad)
        exact l.not_ge ((last _ r h).trans wt)
      exact j.oldArm_held now ht.2 same (Nat.le_succ _)
    exact j.last_life f dry cap old ht.1 (wv.trans hi) tw stamp
      (j.oldArm_held now wv eq.symm le_rfl) (j.data_eq eq 0).2.2.2.symm no
  have c : IntervalChecks j.M j.h x (u+j.s.high) v := by
    refine ⟨j.ground.tests,j.ground.regular.right,j.ground.regular.finite,
      fun t l r => (j.ground.letters _ (live t ⟨l,r⟩).1.1.1).1,fun t l r => ?_⟩
    have h : a+2*j.s.high < t := old.trans_lt
      ((lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered)).trans_le l)
    exact (j.clear_view dry _ t h.not_ge (r.trans hi) (live t ⟨l,r⟩).1.1 t le_rfl
      (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))).2
  obtain ⟨t,l,r,off⟩ := (actualPurge j).interrupt c (by
    change u+j.s.high+266*j.s.high ≤ v
    rwa [show u+j.s.high+266*j.s.high = u+267*j.s.high by ring])
  have run := live t ⟨l,r⟩
  have t₀ : u ≤ t := le_self_add.trans l
  apply no
  apply j.inward_paid f run cap (j.zero_clear f dry (lo.trans t₀) (r.trans hi))
    off _ ⟨t₀,r.trans hi⟩
  unfold radius
  rw [j.same_address run.1.1 now.1.1]

theorem inward_member (f : Gap15.funded j.s) (dry : j.clearBand o a b)
    (now : resident j.r j.h o ⟨x,v⟩)
    (young : (headAt j.r j.h ⟨x,v⟩).age.val ≤ n)
    (old : priorPhase j.s a v ((headAt j.r j.h ⟨x,v⟩).age.val+k))
    (span : radius j.r j.h ⟨x,v⟩ < l) (cap : n+l ≤ Gap15.stopAt j.s)
    (lo : paidPitch j.s (a+2*j.s.high) j.s.Q ≤ u)
    (time : u+((l*267:ℕ):Time)*j.s.high ≤ v) (hi : v ≤ b) :
    ∃ t ∈ Set.Icc u b, ∃ y, resident j.r j.h o ⟨y,t⟩ ∧
      (headAt j.r j.h ⟨y,t⟩).kind = .member ∧
      (headAt j.r j.h ⟨y,t⟩).age.val ≤ n+l ∧
      priorPhase j.s a t ((headAt j.r j.h ⟨y,t⟩).age.val+(k+2*l)) := by
  induction l generalizing n k x v with
  | zero => omega
  | succ l ih =>
    by_cases mem : (headAt j.r j.h ⟨x,v⟩).kind = .member
    · exact ⟨v,⟨le_self_add.trans time,hi⟩,x,now,mem,by omega,old.weaken le_rfl (by omega)⟩
    rw [show u+(((l+1)*267:ℕ):Time)*j.s.high =
      u+((l*267:ℕ):Time)*j.s.high+267*j.s.high by push_cast; ring] at time
    obtain ⟨t,ht,y,res,size,bound,phase⟩ :=
      j.inward_price f dry ⟨⟨now,mem,young⟩,old⟩ (by omega) (lo.trans le_self_add) hi time
    obtain ⟨w,hw,z,g,h,d,charge⟩ :=
      ih res bound phase (by omega) (by omega) ht.1 ht.2
    exact ⟨w,hw,z,g,h,by omega,charge.weaken le_rfl (by omega)⟩

end Stage
end
end Gacs.Paper.Frontier

