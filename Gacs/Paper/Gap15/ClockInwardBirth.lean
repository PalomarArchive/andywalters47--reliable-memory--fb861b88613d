module

public import Gacs.Paper.Gap15.ClockInward

/-! G · §16.4 → §20.2. Any re-entry into the low-age range from a different occupant is a paid animation at an actual input. The inward parent then has precisely the new age. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ}

def above (o x : ℤ) (n : ℕ) (y : j.L.S) :=
  let h := (j.cell y).2.repair.toCell
  h.kind.live → h.kind ≠ .germ → x = o+h.addr.val*(j.s.B:ℤ) → h.kind ≠ .member →
    n < h.age.val

theorem inward_birth (f : Gap15.funded j.s) (dry : j.clearBand o a b)
    (now : j.thin o x v n) (cap : n ≤ Gap15.stopAt j.s)
    (low : a+2*j.s.high ≤ u) (hi : v ≤ b)
    (old : u+j.s.high ≤ t) (time : t ≤ v)
    (empty : ¬j.thin o x t n) : j.inward o x u v n := by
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
    (born.2.2.trans cap).trans_lt ((le_self_add.trans le_self_add).trans_lt f.cover)
  obtain ⟨_,y,h,_,same,rad,_⟩ :=
    j.arm_issuer (j.physical _ _ _ hit) p₀ born.1 born.2.1 age'
  refine ⟨m,⟨?_,le_self_add.trans (mz.trans r)⟩,y,h,?_,?_⟩
  · exact le_of_add_le_add_right ((old.trans (l.trans lim).le))
  · unfold radius at rad ⊢
    rw [← j.same_address born.1 now.1]
    exact rad
  rw [same]
  exact born.2.2.trans (Nat.le_succ _)


end Stage

end
end Gacs.Paper.Frontier
