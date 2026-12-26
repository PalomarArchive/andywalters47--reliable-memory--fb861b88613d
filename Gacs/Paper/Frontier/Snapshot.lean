module

public import Gacs.Paper.S20.Route
public import Gacs.Paper.S17.Colony

/-! G → F. Connect the §17.2 recovered row to Definition 19.5, keeping clock straddling and date selection explicit. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {c : Controls r} {M : Ten.Rob L.S L.D}
    {x y : ℤ} {a b u v t : Time}

/-- The §17 row uses the exact reader that §20 plays, including
body stride. No new decoder or rounding of time is inserted. -/
theorem sameRow (w : M.B = s.B) :
    Seventeen.row (scene r h c M) x u = stateRow r h x u := by
  funext i
  change (c.actor (h (x+i*(M.B:ℤ)) u)).toCell = r.state (h (x+i*(s.B:ℤ)) u)
  rw [w,c.observed]

/-- A straddling link requires a zero and a terminal age in
the same row. Only that case is excluded in this test. -/
def noCut (s : Level) (f : ℕ → Cell s) :=
  ¬∃ i < s.Q, ∃ j < s.Q, (f i).age.val = 0 ∧ (f j).age.val = s.U-1

/-- Address recovery and a no-cut test give a valid decoding
row. Crossing the work-period cut is not excluded by 17.2. -/
theorem members_of_addressed (w : M.B = s.B) (letter : M.L = L.L)
    (g : Fifteen.Ground (scene r h c M))
    (z : Seventeen.addressed (scene r h c M) x u)
    (k : noCut s (stateRow r h x u)) : members r h x u := by
  unfold Seventeen.addressed at z
  rw [sameRow w] at z
  refine ⟨z.1,⟨z.1.1,?_⟩,?_⟩
  · intro i hi
    rcases (z.1.1.2 i hi).2.2.1 with m|d
    · exact m.1
    apply False.elim
    apply k
    rcases d.2 with ⟨_,e⟩|⟨_,e⟩
    · exact ⟨i,by omega,i+1,hi,e⟩
    exact ⟨i+1,hi,i,by omega,e⟩
  intro i hi
  refine ⟨?_,(z.2 i hi).1⟩
  rw [←letter]
  apply (g.letters _ _).1
  change (c.actor (h (Nineteen.place s x i) u)).toCell.kind.live
  rw [c.observed]
  exact z.1.1.1 i hi

/-- Recover the final update of a finite real colony and
the entire row at that update. No simultaneous clock is needed. -/
theorem finalStamp (d : Regular L.L.vacancy s.B h) (x : ℤ) (t : Time) :
    ∃ z ≤ t, (∃ i < s.Q, switch h (Nineteen.place s x i) z) ∧
      ∀ i < s.Q, ∀ u, z ≤ u → u ≤ t → h (Nineteen.place s x i) u = h (Nineteen.place s x i) t := by
  choose time past sw _ last using fun i : ℕ => Thirteen.latest d.right d.finite (Nineteen.place s x i) t
  have q : 0 < s.Q := by have := (stages s).1; omega
  obtain ⟨i,k,top⟩ := Finset.exists_max_image (Finset.range s.Q) time
    ⟨0,Finset.mem_range.mpr q⟩
  refine ⟨time i,past i,⟨i,Finset.mem_range.mp k,sw i⟩,?_⟩
  intro j hj u eu ut
  by_contra neq
  obtain ⟨v,lv,vt,e⟩ := change_between d.right ut (Ne.symm neq)
  exact lv.not_ge ((last j v vt e).trans ((top j (Finset.mem_range.mpr hj)).trans eu))

/-- A reader snapshot is unchanged if every constituent
letter at an eligible address is unchanged. -/
theorem hold_members (z : members r h x t)
    (e : ∀ i < s.Q, h (Nineteen.place s x i) u = h (Nineteen.place s x i) t) : members r h x u := by
  have eq (i : ℕ) (k : i < s.Q) : stateRow r h x u i = stateRow r h x t i :=
    congrArg r.state (e i k)
  have d : domain true (stateRow r h x u) s.Q := by
    refine ⟨fun i hi => ?_,fun i hi => ?_⟩
    · rw [eq i hi]; exact z.1.1.1 i hi
    rw [eq i (by omega),eq (i+1) hi]
    exact z.1.1.2 i hi
  refine ⟨⟨d,?_⟩,⟨d,?_⟩,?_⟩
  · intro i hi
    rw [eq i hi]; exact z.1.2 i hi
  · intro i hi
    rw [eq i (by omega),eq (i+1) hi]; exact z.2.1.2 i hi
  intro i hi
  rw [eq i hi,e i hi]
  exact z.2.2 i hi

end
end Gacs.Paper.Frontier
