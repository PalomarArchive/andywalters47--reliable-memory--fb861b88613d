module

public import Gacs.Paper.S19.Decode

/-! Consumer F, the latest-switch argument
of 19.5 as used on pp.194–197. Keep the
absence of upper marks explicit while
reading backwards from the observation. -/

@[expose] public section

namespace Gacs.Paper.Nineteen

open MeasureTheory Eleven SelfOrg Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L A : Layer} (r : Reader s L A)
    (h : History ℤ L.S) {x : ℤ} {v t u : Time}

/-- Moving the observation back to
an intermediate time preserves the same
last qualifying switch. -/
theorem earlier_last (j : last r h x v t) (l : v ≤ u) (k : u ≤ t) :
    last r h x v u :=
  ⟨l,k.trans_lt j.2.1,j.2.2.1,fun _ a b => j.2.2.2 _ a (b.trans k)⟩

/-- The latest qualifying time is
unique even when the observation moves
across the expiry of an older switch. -/
theorem unique_last (e : last r h x v t) (k : last r h x u t) : v = u :=
  le_antisymm (le_of_not_gt fun p => k.2.2.2 v p e.1 e.2.2.1)
    (le_of_not_gt fun p => e.2.2.2 u p k.1 k.2.2.1)

/-- At an unmarked date, the qualifying last lower switch gives
the proposed letter before the conflict check. -/
theorem proposed_at_last (d : discrete h) (j : last r h x v t) (e : ¬marked s L h x t) :
    proposal r h x t = fromRow r h x v := by
  obtain ⟨a,rfl⟩ := grid_candidate r h x d j.2.2.1
  have k : (choices r h x ⌊t⌋₊).Nonempty :=
    ⟨a,(in_choices r h x).mpr ⟨j.1,j.2.1,j.2.2.1⟩⟩
  rw [proposal,ite_eq_right e,dite_eq_left k,unique_last r h (latest r h x d t k) j]

/-- With no occupied competing origin an unmarked stamp reads
as the specified letter after the conflict check as well. -/
theorem at_last (d : discrete h) (j : last r h x v t) (e : ¬marked s L h x t)
    (k : unobstructed r h x t) : decoded r h x t = fromRow r h x v :=
  (retain r h k).trans (proposed_at_last r h d j e)

/-- A present upper state at a switch
in a clear, uncontested lookback interval is
decoded from the present lower row itself.
An older candidate could not switch now. -/
theorem capture_at_switch (d : discrete h) (e : A.L.present (decoded r h x t))
    (p : switch (decoded r h) x t)
    (clean : ∀ z, z ≤ t → t < z+lookback s → ¬marked s L h x z ∧ unobstructed r h x z) :
    captures r h x t ∧ accepted r.tracks (block s L h x t) ∧
      decoded r h x t = fromRow r h x t := by
  obtain ⟨a,k,⟨c,at_c,v₀⟩,v₁⟩ := actual r h d e
  have same : a = t := by
    by_contra g
    have l := lt_of_le_of_ne k.1 g
    rcases p with m|⟨z,q,n⟩
    · exact l.not_ge (m.symm ▸ zero_le)
    have r₀ : leftValue (decoded r h) x t (fromRow r h x a) :=
      ⟨a,l,fun b e₀ e₁ => at_last r h d (earlier_last r h k e₀.le e₁.le)
        (clean b e₁.le (k.2.1.trans (add_lt_add_left e₀ _))).1
        (clean b e₁.le (k.2.1.trans (add_lt_add_left e₀ _))).2⟩
    exact n (v₁.trans (left_unique r₀ q))
  subst a
  have same' : c = t := by
    by_contra wrong
    have ct := lt_of_le_of_ne at_c.1.2.1 wrong
    rcases p with m|⟨z,q,n⟩
    · exact ct.not_ge (m.symm ▸ zero_le)
    have pos : 0 < (lookback s:Time) := by
      have scale := (stages s).1
      have size : 0 < s.Q := by omega
      have up := (scales_pos s.plan.large s.n).2.2
      unfold lookback
      positivity
    have back := tsub_lt_self (zero_le.trans_lt ct) pos
    have held : leftValue (decoded r h) x t (fromRow r h x t) := by
      refine ⟨max c (t-lookback s),max_lt ct back,?_⟩
      intro b lo hi
      have near : t < b+lookback s := by
        by_contra! e'
        exact ((le_max_right _ _).trans_lt lo).not_ge (le_tsub_of_add_le_right e')
      obtain ⟨y,stamp,pick⟩ := at_c.recent d k ((le_max_left _ _).trans lo.le) hi.le
      have g := clean _ hi.le near
      exact (at_last r h d stamp g.1 g.2).trans
        ((retained_at d pick).trans (retained_at d at_c).symm)
    exact n (v₁.trans (left_unique held q))
  subst c
  exact ⟨at_c.1.1,v₀,v₁⟩

/-- Existing consumers of an occupied switch can still use the
literal packet at the switching row. This includes age-zero startup. -/
theorem at_switch (d : discrete h) (e : A.L.present (decoded r h x t))
    (p : switch (decoded r h) x t)
    (clean : ∀ z, z ≤ t → t < z+lookback s → ¬marked s L h x z ∧ unobstructed r h x z) :
    candidate r h x t ∧ accepted r.tracks (block s L h x t) ∧
      decoded r h x t = fromRow r h x t := by
  obtain ⟨c,w⟩ := capture_at_switch r h d e p clean
  exact ⟨c.1,w⟩

end
end Gacs.Paper.Nineteen
