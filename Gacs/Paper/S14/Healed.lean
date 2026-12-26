module

public import Gacs.Paper.S14.EndWait

/-! The healing arm of Lemma 14.18(a), using the
actual recipient-side guard and direction. This is
the equal-age realization of Adapt in the text.
No claim that every missing address can be reached. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
variable {s : Level} (u : Input (Repair s)) (j : Bool) (w : Counter p₁)

/-- A successful literal 14.20 call from a valid
donor gives an inner address for the new member.
The donor is strictly closer to the center. -/
theorem heal_address (v : valid (u.side j).toCell)
    (h : healAction u j w = .animate) :
    ∃ i : Address s, innerAddr s i.val ∧
    (u.side j).addr.val = i.val + sign j ∧
    |(u.side j).addr.val-center s| < |i.val-center s| := by
  have a := ((heal_animates _ _ _).mp h).2.2.1
  have l := a.2.2.2.1
  have k : innerAddr s (u.side j).addr.val := by
    have b := v.1
    simpa only [Twelve.legal,l] using b
  have m : ¬endCell (!j) (u.side j).toHead :=
    fun e => a.2.1.2 (Or.inl ⟨l,e⟩)
  unfold endCell index at m
  rw [Int.emod_eq_of_lt k.1 k.2] at m
  have p := (stages s).1
  have z : innerAddr s ((u.side j).addr.val-sign j) := by
    cases j <;> simp [innerAddr,endAddr,sign] at k m ⊢ <;> omega
  refine ⟨⟨(u.side j).addr.val-sign j,?_⟩,z,by simp,?_⟩
  · unfold innerAddr at z; rw [Set.mem_Ico]; omega
  · have d := a.2.2.2.2.2.1
    cases j <;> simp only [towards,sign,Bool.false_eq_true,ite_false,ite_true] at d ⊢
    · rw [abs_of_nonneg (by omega),abs_of_nonneg (by omega)]; omega
    · rw [abs_of_nonpos (by omega),abs_of_nonpos (by omega)]; omega

def healsFrom (d : Bool) (k : Kind) := k = .member ∧ healAction u d w = .animate

/-- A successful 14.20 call supplies a legal
member, an actual animation explanation, a unique
parent, the sibling and color tests at the read, and
a strictly nearer donor. -/
theorem heal_parent (v : valid (u.side j).toCell)
    (h : healAction u j w = .animate) :
    ∃ i : Address s,
      let child := animate u.center.toCell (u.side j).toCell .member i
      valid child ∧ parent (repairActors u) child (healsFrom u w) j ∧
      sameWork child (u.side j).toCell j ∧ siblings child (u.side j).toCell j ∧
      child.age = (u.side j).age ∧ child.color = (u.side j).color ∧
      ahead (u.side j).toCell child := by
  obtain ⟨i,l,e,t⟩ := heal_address u j w v h
  have a := ((heal_animates _ _ _).mp h).2.2.1
  have b := a.2.2.2.1
  have r : compatible (u.side j).toCell j .member := by
    simp [compatible,b,Kind.live]
  have f : adapt (repairActors u) j = .animate := by
    unfold healAction at h
    split at h <;> simp_all only [reduceCtorEq]
  obtain ⟨z,k,c⟩ := animation u.center.toCell _ _ e r
  refine ⟨i,animate_valid u.center.toCell _ v l,?_,
    animation_work _ _ _ e r,z,k,c,t⟩
  apply winner
  · exact fun d _ m => ((heal_animates _ _ _).mp m.2).2.2.1.2.2.2.2.2.2
  exact ⟨⟨rfl,h⟩,f,e,r,rfl⟩

end
end Gacs.Paper.Fourteen
