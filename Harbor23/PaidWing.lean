module

public import Harbor23.WingLine

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.PaidWing
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open WingLine
open scoped Classical ENNReal Control
noncomputable section
set_option maxRecDepth 3200
set_option maxHeartbeats 1200000
variable {p : Design} {e : ℝ} {j : Stage p e}
  {o x y : ℤ} {a b t u v w l : Time} {n : ℕ} {D dye : Bool}

def Here (j : Stage p e) (o x : ℤ) (l v : Time) (n : ℕ) (D dye : Bool) :=
  j.thin o x v n ∧ j.priorCell o l ⟨x,v⟩ ∧ badge D dye (headAt j.r j.h ⟨x,v⟩)

theorem Here.held (h : Here j o x l v n D dye) (tv : t ≤ v) (eq : j.h x t = j.h x v) :
    Here j o x l t n D dye := by
  have hd := (j.data_eq eq 0).1
  refine ⟨?_,⟨?_,?_,h.2.1.2.2.prev tv (j.data_eq eq 0).2.2.1.symm⟩,hd ▸ h.2.2⟩
  · simpa only [thin,resident,hd] using h.1
  · simpa only [resident,hd] using h.1.1
  rw [hd];exact h.2.1.2.1

def Next (j : Stage p e) (o x : ℤ) (l u v : Time) (n : ℕ) (D dye : Bool) :=
  ∃ t ∈ Set.Icc u v, ∃ y, j.priorCell o l ⟨y,t⟩ ∧
    radius j.r j.h ⟨y,t⟩+1 = radius j.r j.h ⟨x,v⟩ ∧
    (headAt j.r j.h ⟨y,t⟩).age.val ≤ n+1 ∧ badge D dye (headAt j.r j.h ⟨y,t⟩)

theorem pass (tie : Tie j) (dry : j.clearBand o a b) (low : a+4*j.s.high ≤ u)
    (now : Here j o x l v n D dye) (hi : v ≤ b) (date : t ∈ Set.Icc (u+j.s.high) v) :
    Next j o x (l+j.s.high) u v n D dye ∨ Here j o x (l+j.s.high) t n D dye := by
  have weak (q : Time) (k : ℕ) (z : priorPhase j.s l q k) :
      priorPhase j.s (l+j.s.high) q k := z.trans (add_le_add le_self_add le_rfl)
  suffices h : ∀ r, t ≤ r → r ≤ v → switch j.h x r → Here j o x l r n D dye →
      Next j o x (l+j.s.high) u v n D dye ∨ Here j o x (l+j.s.high) t n D dye by
    obtain ⟨r,rv,sw,eq,last⟩ := Thirteen.latest j.ground.regular.right j.ground.regular.finite x v
    rcases le_total t r with early|late
    · exact h _ early rv sw (now.held rv eq.symm)
    have same : j.h x v = j.h x t := by
      by_contra unequal
      obtain ⟨b,tb,bv,on⟩ := Thirteen.change_between j.ground.regular.right date.2 unequal
      exact tb.not_ge ((last b bv on).trans late)
    have g := now.held date.2 same.symm
    exact .inr ⟨g.1,⟨g.2.1.1,g.2.1.2.1,weak _ _ g.2.1.2.2⟩,g.2.2⟩
  intro r tr rv sw h
  obtain ⟨k,rfl⟩ := switches_integer j.gridline sw
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases tr.eq_or_lt with eq|early
    · subst t;exact .inr ⟨h.1,⟨h.2.1.1,h.2.1.2.1,weak _ _ h.2.1.2.2⟩,h.2.2⟩
    obtain ⟨w,stamp,st,_⟩ := Thirteen.prior j.ground.regular.finite (zero_le.trans_lt early) sw
    have deep : ¬j.fresh a k := by
      change ¬(k:Time) ≤ a+2*j.s.high
      exact ((add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) zero_le)).trans
        (low.trans (le_self_add.trans date.1)) |>.trans_lt early).not_ge
    have bound := rv.trans hi
    obtain ⟨occ,lag,past⟩ := j.late_prior dry deep bound h.1.1 st
    obtain ⟨_,g⟩ := j.clear_view dry _ _ deep bound h.1.1 k le_rfl
      (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))
    obtain ⟨z,wz,zk,_,eq,hit⟩ := observation j.ground.tests j.ground.regular.right
      j.ground.regular.finite stamp st occ g
    have act := j.physical _ _ _ hit
    have uw : u ≤ w := le_of_add_le_add_right ((date.1.trans tr).trans lag)
    have after : a+3*j.s.high < w := lt_of_add_lt_add_right
      (by rw [show a+3*j.s.high+j.s.high = a+4*j.s.high by ring];exact (low.trans (le_self_add.trans date.1)).trans_lt early |>.trans_le lag)
    change j.h x z = j.h x w at eq
    have hd := (j.data_eq eq 0).1
    rcases (j.arm_back dry deep bound h.1.1 h.1.2.1 stamp st).2 with prev|⟨sleep,_⟩
    · have sub := prev.2.2.trans_lt (h.2.1.2.1.resolve_right h.1.2.1)
      have free := j.cold_arm dry after (st.1.le.trans bound) prev.1 prev.2.1
      have pr := j.old_read st wz.le zk act h.2.1 prev.1 (.inl sub) free
      have live := prev.1.1
      rw [←hd] at live
      have color : badge D dye (headAt j.r j.h ⟨x,w⟩) := by
        rw [←hd]; exact WingLine.older act live h.2.2 h.1.2.1
      have k₀ : Here j o x l w n D dye := ⟨⟨prev.1,prev.2.1,prev.2.2.trans h.1.2.2⟩,pr,color⟩
      rcases le_total t w with tw|wt
      · obtain ⟨r,rfl⟩ := switches_integer j.gridline stamp
        exact ih r (by exact_mod_cast st.1) tw (st.1.le.trans rv) stamp k₀
      have te := throughout j.ground.regular.right st wt early
      have same := (j.data_eq te 0).1
      right
      refine ⟨?_,⟨?_,?_,?_⟩,?_⟩
      · simpa only [thin,resident,same] using k₀.1
      · simpa only [resident,same] using pr.1
      · rw [same];exact pr.2.1
      · rw [(j.data_eq te 0).2.2.1]
        have debt := pr.2.2
        unfold priorPhase at debt ⊢
        have pay := add_le_add_left debt j.s.high
        rw [add_right_comm,add_right_comm l] at pay
        exact (add_le_add (early.le.trans lag) le_rfl).trans pay
      · rw [same];exact color
    rw [←hd] at sleep
    have latent : (j.data x z).kind = .latent := by
      apply by_contradiction
      intro n
      have actual : (j.data x z).kind ≠ .vac := by
        unfold data;rw [eq];exact (p.present j.n _).mp occ
      exact sleep ⟨actual,n⟩
    have high := early_of_calm (h.2.1.2.1.resolve_right h.1.2.1)
    obtain ⟨dir,y,old,_,same,dist,sib,_⟩ := j.arm_issuer act latent h.1.1 h.1.2.1 high
    have seen : priorPhase j.s l z (age j.r j.h ⟨y,z⟩ 0) :=
      h.2.1.2.2.prev (le_self_add.trans zk) (by unfold age;rw [same])
    left
    refine ⟨z,⟨uw.trans wz.le,le_self_add.trans (zk.trans rv)⟩,
      y,⟨old,.inl (by rw [same];exact h.2.1.2.1.resolve_right h.1.2.1),weak _ _ seen⟩,?_,?_,?_⟩
    · unfold radius at dist ⊢
      rw [j.same_address now.1.1 h.1.1];exact dist
    · rw [same];exact h.1.2.2.trans (Nat.le_succ _)
    have link := sib.2.2.1.resolve_right (fun cut => by
      have g := congrArg Fin.val same
      rcases cut.crossing with d|d
      · exact high.ne (g.symm.trans d.2.2)
      exact high.ne d.2.2)
    exact WingLine.touch tie dir sib link h.1.2.1 h.2.2


theorem step (tie : Tie j) (f : Gap15.funded j.s) (dry : j.clearBand o a b)
    (low : a+4*j.s.high ≤ u)
    (now : Here j o x l v n D dye) (cap : n+1 ≤ Gap15.stopAt j.s) (hi : v ≤ b)
    (start : l+j.s.high ≤ u) (time : u+267*j.s.high ≤ v) :
    Next j o x (l+j.s.high) u v n D dye := by
  by_contra no
  have kept (t : Time) (ht : t ∈ Set.Icc (u+j.s.high) v) :=
    (pass tie dry low now hi ht).resolve_left no
  have c : IntervalChecks j.M j.h x (u+j.s.high) v := by
    refine ⟨j.ground.tests,j.ground.regular.right,j.ground.regular.finite,
      fun t lt rt => (j.ground.letters _ (kept t ⟨lt,rt⟩).1.1.1).1,fun t lt rt => ?_⟩
    have h : a+2*j.s.high < t :=
      ((add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) zero_le)).trans low).trans_lt
        ((lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered)).trans_le lt)
    exact (j.clear_view dry _ t h.not_ge (rt.trans hi) (kept t ⟨lt,rt⟩).1.1 t le_rfl
      (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))).2
  obtain ⟨t,lo,up,off⟩ := (actualPurge j).interrupt c (by
    change u+j.s.high+266*j.s.high ≤ v
    rwa [show u+j.s.high+266*j.s.high = u+267*j.s.high by ring])
  have h := kept _ ⟨lo,up⟩
  have ut : u ≤ t := le_self_add.trans lo
  have p0 := j.prior_age h.2.1 (start.trans ut)
  obtain ⟨b,g,kind,free⟩ := j.thin_parent h.1 (by omega)
  have touch : supportsAt (neighborsAt j.A x t) b := by
    by_contra missing
    exact off ⟨b,⟨h.1.1.1,missing,free⟩,.inr (.inl h.1.2.1)⟩
  let y := Gap15.near j.A x b
  have kin : siblings (headAt j.r j.h ⟨x,t⟩) (headAt j.r j.h ⟨y,t⟩) b := (Locus.contact touch).1
  have young := early_of_calm (h.2.1.2.1.resolve_right h.1.2.1)
  have sib := kin.2.2.1.resolve_right (fun c => by
    rcases c.crossing with k|k
    · exact p0.ne' k.2.1
    exact young.ne k.2.2)
  have rad := parent_radius kind (j.legal_read x t) sib.2.1
  have leA : (headAt j.r j.h ⟨x,t⟩).age.val ≤ (headAt j.r j.h ⟨y,t⟩).age.val ∧
      (headAt j.r j.h ⟨y,t⟩).age.val ≤ n+1 := by
    have z := h.1.2.2
    rcases sib.1 with ⟨far,_⟩|⟨_,q⟩
    · unfold Thirteen.ahead centerDist at far
      have cast := congrArg (Nat.cast (R:=ℤ)) rad
      simp only [Nat.cast_add,Nat.cast_one,Int.natCast_natAbs] at cast
      omega
    unfold Thirteen.layer at q
    omega
  have high := f.cover
  have year : 1 ≤ Gap15.splitYears := by unfold Gap15.splitYears; decide
  apply no
  refine ⟨t,⟨ut,up⟩,y,⟨⟨kin.2.1,mt sib.2.2.1.mpr h.1.1.2.1,?_⟩,.inl (show (headAt j.r j.h ⟨y,t⟩).age.val < j.s.U-2 by omega),?_⟩,?_,leA.2,?_⟩
  · change Ten.shift x b j.s.B = _
    rw [sib.2.1,add_mul,← add_assoc,← show x = _ from h.1.1.2.2]
    cases b <;> simp [Ten.shift,sign,sub_eq_add_neg]
  · refine h.2.1.2.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) zero_le))
    unfold age;exact Nat.add_le_add_right leA.1 _
  · unfold radius
    rw [j.same_address now.1.1 h.1.1];exact rad
  exact WingLine.touch tie b kin sib h.1.2.1 h.2.2
end
end Gacs.Paper.Frontier.Stage.PaidWing
