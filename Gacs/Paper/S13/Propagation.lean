module

public import Gacs.Paper.S13.Corner

/-! Mixed edges require an additional check at a cut.
Keep those cases separate from Lemma 13.12. -/

@[expose] public section

namespace Gacs.Paper.Thirteen

open MeasureTheory Twelve
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {x y : Cell s} {j : Bool}

/-- A germ at either ultimate limit has the
corresponding colony end residue. -/
theorem germ_end (e : y.addr.val = germEnd s j) : endCell j y.toHead := by
  unfold endCell index
  rw [e]
  have a := (stages s).1
  cases j
  · simp [germEnd,endAddr,neg_mul]
  · simp only [germEnd,endAddr,ite_true]
    rw [show 3*(s.Q:ℤ)-1 = (s.Q:ℤ)-1+2*(s.Q:ℤ) by omega]
    rw [Int.add_emod,Int.mul_emod_left,add_zero,Int.emod_emod,
      Int.emod_eq_of_lt (by omega) (by omega)]

/-- In the same work period the protection of a
non-end germ facing outwards would also protect the
next outward sibling, which is thus not exposed. -/
theorem germ_step (a : sameWork x y (!j)) (e : ¬ endCell j y.toHead)
    (k : y.kind = .germ) (p : legitimate y j) : legitimate x j := by
  have d := a.2.1
  have b : outward y j ∧ y.age.val < s.stop := by
    have h : y.addr.val ≠ germEnd s j := fun f => e (germ_end f)
    simpa [legitimate,k,Kind.extension,h] using p
  obtain ⟨u,v⟩ := farther d b.1
  have t : layer y x := a.1.elim (fun g => False.elim (lt_asymm g.1 v)) And.right
  exact Or.inr (Or.inr (Or.inr ⟨a.2.2.1.mpr k,u,Or.inl (t.1.trans_lt b.2)⟩))

/-- All synchronous edge-loss cases for the stated
guards. Only a straddling newborn germ or the two
first expansion ages can prevent propagation of exposure
when the surviving record is unchanged. -/
theorem edge_loss {u : Ten.Input (Cell s)}
    (vx : valid x) (vy : valid u.center) (p : ¬legitimate x j)
    (sib : siblings x u.center (!j)) (lost : ¬paired u j)
    (e : ¬endCell j u.center.toHead) :
    exposed u j ∨ (u.center.kind = .germ ∧ u.center.age.val = 0 ∧ straddle x u.center) ∨
      (x.age.val = 0 ∧ u.center.age.val = 1) ∨
      (x.age.val = s.growing ∧ u.center.age.val = s.growing+1) := by
  by_cases g : legitimate u.center j
  · right
    by_cases k : u.center.kind = .germ
    · left
      rcases sib.2.2.1 with h|h
      · exact False.elim (p (germ_step h e k g))
      have m : u.center.addr.val ≠ germEnd s j := fun b => e (germ_end b)
      have a : outward u.center j ∧ u.center.age.val < s.stop := by
        simpa [legitimate,k,Kind.extension,m] using g
      refine ⟨k,?_,h.2⟩
      have q := stages s
      have z := h.2
      simp only [straddle,cutPair] at z
      omega
    · exact Or.inr (propagation vx vy p sib k e g)
  exact Or.inl ⟨sib.2.1,lost,g⟩

end
end Gacs.Paper.Thirteen
