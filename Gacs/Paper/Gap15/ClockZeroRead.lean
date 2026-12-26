module

public import Gacs.Paper.Gap15.ClockZeroPort

/-! G · §16.4 → §20.2. Purge forces a real support observation in any 266-dwell window of a surviving zero arm. Project the observed neighbor to its true address at that time. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {d : Bool}

theorem same_address (first : resident j.r j.h o ⟨x,t⟩)
    (second : resident j.r j.h o ⟨x,v⟩) :
    (headAt j.r j.h ⟨x,t⟩).addr.val = (headAt j.r j.h ⟨x,v⟩).addr.val := by
  have pos : 0 < (j.s.B:ℤ) := by exact_mod_cast (limits j.s).2.1
  exact mul_right_cancel₀ pos.ne' (add_left_cancel (first.2.2.symm.trans second.2.2))

theorem zero_read (dry : j.clearBand o a b) (now : j.zeroArm o x v)
    (out : arm j.s d (headAt j.r j.h ⟨x,v⟩).addr.val) (hi : v ≤ b)
    (lo : a+2*j.s.high < u) (enough : u+266*j.s.high ≤ v) :
    ∃ t ∈ Set.Icc u (u+266*j.s.high),
      (j.zeroArm o (Gap15.near j.A x d) t ∧
        (headAt j.r j.h ⟨Gap15.near j.A x d,t⟩).addr.val =
          (headAt j.r j.h ⟨x,v⟩).addr.val + sign d) ∨
        j.lastOutside (Gap15.near j.A x d) t := by
  have past {t : Time} (l : u ≤ t) (r : t ≤ u+266*j.s.high) :=
    j.zero_earlier dry (lo.le.trans l) (r.trans enough) hi now
  have chk : IntervalChecks j.M j.h x u (u+266*j.s.high) := by
    refine ⟨j.ground.tests,j.ground.regular.right,j.ground.regular.finite,
      fun t l r => (j.ground.letters _ (past l r).1.1).1,fun t l r => ?_⟩
    exact (j.clear_view dry _ t (lo.trans_le l).not_ge (r.trans (enough.trans hi))
      (past l r).1 t le_rfl (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))).2
  obtain ⟨t,l,r,k⟩ := (actualPurge j).interrupt chk le_rfl
  have zero := past l r
  have cover : supportsAt (neighborsAt j.A x t) d := by
    by_contra off
    exact k ⟨d,⟨zero.1.1,off,zero_uncovered zero.2.1 zero.1.2.1 zero.2.2⟩,
      .inr (.inl zero.2.1)⟩
  have tether : siblings (headAt j.r j.h ⟨x,t⟩)
      (headAt j.r j.h ⟨Gap15.near j.A x d,t⟩) d := (Locus.contact cover).1
  have same := j.same_address zero.1 now.1
  obtain ⟨m,what⟩ := arm_tether (same.symm ▸ out) (j.legal_read _ _) zero.1.2.1 zero.2.2 tether
  refine ⟨t,⟨l,r⟩,?_⟩
  rcases what with ⟨g,h,k⟩|old
  · refine .inl ⟨⟨⟨tether.2.1,g,?_⟩,m,k⟩,h.trans (congrArg (· + sign d) same)⟩
    change Ten.shift x d j.s.B = _
    rw [h,add_mul,← add_assoc,← show x = _ from zero.1.2.2]
    cases d <;> simp [Ten.shift,sign,sub_eq_add_neg]
  exact .inr ⟨tether.2.1,m,old⟩


end Stage

end
end Gacs.Paper.Frontier
