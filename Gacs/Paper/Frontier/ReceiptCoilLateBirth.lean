module

public import Gacs.Paper.Frontier.ReceiptCoilLateRim

/-! §16.4. Specialization of inward_birth retaining the physical displacement and the exact issued age. The issuer argument only needs a cut below the terminal age. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {e : ℝ} {j : Stage p e}
  {o x y : ℤ} {a b t u v w : Time} {i k n : ℕ}
set_option maxHeartbeats 800000

theorem lipBirth (j : Stage p e) (dry : j.clearBand o a b)
    (now : j.thin o x v n) (cap : n < j.s.U-1)
    (low : a+2*j.s.high ≤ u) (hi : v ≤ b)
    (old : u+j.s.high ≤ t) (time : t ≤ v)
    (empty : ¬j.thin o x t n) : ∃ t ∈ Set.Icc u v, ∃ y, resident j.r j.h o ⟨y,t⟩ ∧
    |y-x| = (j.s.B:ℤ) ∧ radius j.r j.h ⟨y,t⟩+1 = radius j.r j.h ⟨x,v⟩ ∧
    (headAt j.r j.h ⟨y,t⟩).age.val ≤ n := by
  obtain ⟨z,l,r,sw,bad,prev⟩ := firstExit (P:=j.above o x n) (x:=x)
    j.ground.regular.right j.ground.regular.finite time (by
      intro live g h m
      exact lt_of_not_ge (fun k => empty ⟨⟨live,g,h⟩,m,k⟩)) (by
      intro p
      exact now.2.2.not_gt (p now.1.1 now.1.2.1 now.1.2.2 now.2.1))
  have born : j.thin o x z n := by
    by_contra old
    apply bad
    intro live g h m
    exact lt_of_not_ge (fun k => old ⟨⟨live,g,h⟩,m,k⟩)
  obtain ⟨w,stamp,next,_⟩ := Thirteen.prior j.ground.regular.finite (zero_le.trans_lt l) sw
  have deep : ¬j.fresh a z := ((low.trans (le_self_add.trans old)).trans_lt l).not_ge
  have on := (j.late_prior dry deep (r.trans hi) born.1 next).1
  have inactive := (j.arm_back dry deep (r.trans hi) born.1 born.2.1 stamp next).2.resolve_left
    (fun act => by
      have eq : j.h x (max w t) = j.h x w :=
        throughout j.ground.regular.right next (le_max_left _ _) (max_lt next.1 l)
      have h := prev _ (le_max_right _ _) (max_lt next.1 l)
      change j.above o x n (j.h x (max w t)) at h
      rw [eq] at h
      exact (act.2.2.trans born.2.2).not_gt (h act.1.1 act.1.2.1 act.1.2.2 act.2.1))
  have guard := (j.clear_view dry _ z deep (r.trans hi) born.1 z le_rfl
    (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))).2
  obtain ⟨m,_,mz,lim,eq,hit⟩ := observation j.ground.tests j.ground.regular.right
    j.ground.regular.finite stamp next on guard
  change j.h x m = j.h x w at eq
  have p₀ : (j.data x m).kind = .latent := by
    change (j.cell (j.h x m)).2.kind = _
    rw [eq]
    exact by_contradiction fun h => inactive.1 ⟨(p.present j.n _).mp on,h⟩
  have age' : (headAt j.r j.h ⟨x,z⟩).age.val < j.s.U-1 :=
    born.2.2.trans_lt cap
  obtain ⟨_,y,h,loc,same,rad,_⟩ :=
    j.arm_issuer (j.physical _ _ _ hit) p₀ born.1 born.2.1 age'
  refine ⟨m,⟨?_,le_self_add.trans (mz.trans r)⟩,y,h,loc,?_,?_⟩
  · exact le_of_add_le_add_right ((old.trans (l.trans lim).le))
  · unfold radius at rad ⊢
    rw [← j.same_address born.1 now.1]
    exact rad
  rw [same]
  exact born.2.2

theorem age_from_inner (body : j.BodyStrip o a b i) (on : n < j.s.Q)
    (late : EarlyStrip.margin j a ≤ w) (low : w ≤ u) (high : u ≤ b)
    (now : resident j.r j.h o ⟨x,u⟩)
    (inner : innerAddr j.s (headAt j.r j.h ⟨x,u⟩).addr) :
    (stateRow j.r j.h o w n).age.val ≤ (headAt j.r j.h ⟨x,u⟩).age.val + j.s.Q := by
  let l := (headAt j.r j.h ⟨x,u⟩).addr.val
  have low' : 0 ≤ l := inner.1
  have small : l < j.s.Q := inner.2
  have addr : x = Nineteen.place j.s o l.toNat := by
    unfold Nineteen.place
    rw [Int.toNat_of_nonneg low']
    exact now.2.2
  have row := body.rows u ⟨le_self_add.trans (late.trans low),high⟩
  have fit : l.toNat < j.s.Q := by omega
  have prior := (body.monotone on late low high).trans
    (pitch_distance (s:=j.s) (i:=l.toNat) (n:=j.s.Q) row.2.1 fit n on (by omega) (by omega))
  rw [addr]
  exact prior

end
end Gacs.Paper.Frontier.Stage
