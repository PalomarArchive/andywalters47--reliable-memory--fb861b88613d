module

public import Gacs.Paper.S17.Arrival

/-! Lemma 17.2(4–5) → the repaired work period of §20.
A first arrival at a damaged site, seen in real physical time. All
charges include the held interval containing the first observation. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input Rob)
variable {s : Level} {S D : Type} {M : Rob S D} {h : History ℤ S} {x : ℤ}
    {a t : Time} {p : Portal s M}

/-- A finite switch history has a first transition leaving a test
of the current letter. A late failed test is sufficient. -/
theorem firstExit (r : rightConstant h) (f : finiteSwitches h)
    {P : S → Prop} (l : a ≤ t) (i : P (h x a)) (k : ¬P (h x t)) :
    ∃ b, a < b ∧ b ≤ t ∧ switch h x b ∧ ¬P (h x b) ∧
      ∀ u, a ≤ u → u < b → P (h x u) := by
  have low : ∀ u, a ≤ u → u ≤ t → ¬P (h x u) →
      ∃ v, a < v ∧ v ≤ u ∧ switch h x v ∧ ¬P (h x v) := by
    intro u m _ e
    obtain ⟨v,q,j,eq,y⟩ := latest r f x u
    obtain ⟨w,c,d,g⟩ := change_between r m (show h x u ≠ h x a by rintro q; exact e (q.symm ▸ i))
    rw [eq] at e
    exact ⟨v,c.trans_le (y _ d g),q,j,e⟩
  let A := {b | a < b ∧ b ≤ t ∧ switch h x b ∧ ¬P (h x b)}
  have F : A.Finite := (f x t).subset (fun _ e => ⟨e.2.1,e.2.2.1⟩)
  obtain ⟨v,z⟩ := low t l le_rfl k
  have B : F.toFinset.Nonempty := ⟨v,F.mem_toFinset.mpr z⟩
  have b := F.mem_toFinset.mp (Finset.min'_mem _ B)
  refine ⟨_,b.1,b.2.1,b.2.2.1,b.2.2.2,?_⟩
  intro u j d
  by_contra n
  obtain ⟨w,m,q,e,y⟩ := low u j (d.le.trans b.2.1) n
  exact d.not_ge ((Finset.min'_le _ _ (F.mem_toFinset.mpr
    ⟨m,q.trans (d.le.trans b.2.1),e,y⟩)).trans q)

/-- On an actual call departing from an occupied nonmember
the next letter is either an installation by a legal reviver
or vacancy through the nonadjacent branch. -/
theorem exitKind (u : Input (Repair s)) (j : Bool) (z : Station)
    (q : offer u j) (m : z.kind = u.center.kind)
    (a : z.kind ≠ .vac) (b : z.kind ≠ .member)
    (k : ¬((actualReply u j z).kind ≠ .vac ∧ (actualReply u j z).kind ≠ .member)) :
    ((actualReply u j z).kind = .member ∧ reviver u j z.passive = .animate) ∨
    ((actualReply u j z).kind = .vac ∧ u.adjacent j = false) := by
  by_cases l : z.kind = .latent
  · have g : u.center.kind = .latent := m.symm.trans l
    unfold actualReply at k ⊢
    rw [ite_eq_left l] at k ⊢
    cases w : z.death.dying
    · simp [w] at k
    cases d : u.adjacent j
    · simp
    simp [w,d,passive_effect u j z q g] at k ⊢
    split at k
    · rename_i h₀
      exact ⟨by simp [h₀],(reviver_iff u j z.passive).mpr ⟨q,g,d,h₀⟩⟩
    simp at k
  have y := clear_weaker u j z.passive q (m ▸ (show z.kind.live from ⟨a,l⟩)) (m ▸ b)
  unfold actualReply at k
  rw [ite_eq_right l] at k
  unfold respond at k
  rw [y] at k
  cases w : Fourteen.next z.death <;> simp [w,← m,a,b] at k

end
end Gacs.Paper.Seventeen
