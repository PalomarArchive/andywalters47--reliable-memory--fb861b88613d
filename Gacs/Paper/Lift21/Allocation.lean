module

public import Gacs.Paper.Lift21.SplitCoin

/-! D → C. Preserve the distinction between primary and emergency spending across each adaptively chosen request. -/

@[expose] public section

namespace Gacs.Paper.Lift21

open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section

open Seven (Process Paths Condition Budget covers region allocated pays)
variable {b : Bottom} {c : ℝ} (m : Trial b c) (u : Orbit b) (n : ℕ)
    {V : Seven.Region} {J : Seven.Interval} (S : Pick b J)

/-- Activating a test maintains the smaller, actual fresh-row
allocation of its budget even if the advertised rectangle is wider. -/
theorem activated_part {p : ℝ≥0∞} {E : Condition Request → Set (Sample b)}
    {R : Condition Request → Seven.Region}
    (h : ∀ k, covers m.matrix (R k) (E k) p)
    (sub : ∀ k, R k ⊆ region k.2) (fits : ∀ w, whereSpent S w ⊆ V) :
    ∃ F, Budget m.matrix V p F ∧ allocated F (fun w => R (S.choose w)) ∧
      pays F {w | w ∈ E (S.choose w)} := by
  choose F a d using h
  have k := Seven.activate S p F (p := fun _ => p)
    (fun i => Seven.widen (a i) (sub i)) (fun _ => le_rfl) fits
  refine ⟨_,k.1,?_,?_⟩
  · intro i w r s l
    simp only [Seven.onRow,Seven.active_row]
    split
    · refine (a _).support i _ _ (fun j t =>
        (Seven.old w r t).trans (Seven.old w s t).symm) ?_
      intro x h
      rw [Seven.new,Seven.new,l x h]
    · rfl
  · unfold pays at d
    choose t good using d
    obtain ⟨M,up⟩ := (S.finite.image t).bddAbove
    refine ⟨max M (⌊J.hi⌋₊+1),?_⟩
    intro v hv w y
    have z := max_le_iff.mp hv
    have r : Seven.ready S v w := (S.lies w).2.trans_lt (Nat.lt_of_floor_lt z.2)
    rw [Seven.activated,ite_eq_left r]
    exact good _ v ((up ⟨_,⟨w,rfl⟩,rfl⟩).trans z.1) w y

def primary (w : Sample b) := innerPart b.plan n (S.choose w)

/-- For one stopped observation, a real failure has a unit
witness in either its primary bit or its workspace correction. -/
theorem slot_funds (h : Ready b.plan) (p : Funded u m) (d : Sources u m)
    (fits : ∀ w, whereSpent S w ⊆ V) :
    ∃ M B, Seven.Toss m.matrix V (primary n S) ticket coin M ∧
      Budget m.matrix V extra B ∧ allocated B (whereSpent S) ∧
      ∃ t : ℕ, ∀ k ≥ t, ∀ w ∈ selected m u n S, 1 ≤ M k w ∨ 1 ≤ B k w := by
  choose E F a g r using two_prices m u n h p d
  obtain ⟨M,am,t,y⟩ := Seven.toss_chosen S a (fun _ _ i => i.1) fits
  obtain ⟨B,ab,cb,v,l⟩ := activated_part m S (R := fun k => region k.2)
    g (fun _ => Set.Subset.rfl) fits
  refine ⟨M,B,am,ab,cb,max t v,?_⟩
  intro k o w e
  exact (r _ e).imp (y k ((le_max_left _ _).trans o) w) (l k ((le_max_right _ _).trans o) w)

end
end Gacs.Paper.Lift21
