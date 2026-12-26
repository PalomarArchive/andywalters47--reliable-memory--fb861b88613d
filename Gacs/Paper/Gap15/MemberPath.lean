module

public import Gacs.Paper.Gap15.OpenLeft

/-! G, 15.16 → 15.17. Classify the only possible survivors behind the moving edge. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Fields A}
    {n : ℕ} {b : Boundary p n}

/-- Neither a surviving cycle transition nor a lateral
replacement turns a member back into a germ. -/
theorem older.member {o : ℤ} {a : Time} {k : ℕ} {u v : Event}
    (f : Table A) (w : A.M.B = s.B) (h : Relation.ReflTransGen (older A o a k) u v)
    (m : (atCell A u).kind = .member) : (atCell A v).kind = .member := by
  induction h with
  | refl => exact m
  | @tail y z _ step ih =>
    obtain ⟨_,v₁,t,_,_,_,e,act⟩ := step
    obtain ⟨l,u⟩ := y
    obtain ⟨x,r⟩ := z
    change A.h x r = A.h x t at e
    have q := (same_letter e).1
    rw [q]
    have live : (atCell A ⟨x,t⟩).kind.live := q ▸ v₁.1
    rcases act with ⟨a₀,d,_,_⟩|⟨j,a₀,d⟩
    · change l = x at a₀
      subst l
      have prev : (atCell A ⟨x,u⟩).kind.live := by rw [ih]; trivial
      rcases f.switch _ _ (Table.vertical d prev live) with eq|fin
      · exact eq.1.symm.trans ih
      rcases (finish_survives fin live).2.2.2.2 with c|c
      · exact c
      exact c.symm.trans ih
    change l = near A x j at a₀
    subst l
    exact (d.copy f w).2.2.1.symm.trans ih

namespace Boundary

/-- At the exit time every still-live site of the correct
origin inside the swept interval is a young germ or a member.
Arbitrary active extensions and old germs are excluded. -/
theorem occupants (d : Protocol p) (h : b.Exit 0) (path : b.Moving) (w : b.Rival 0)
    {x : ℤ} (l : inside (b.strip 0) x) (e : fitsRight A (b.strip 0) ⟨x,b.endTime⟩)
    (v : (atCell A ⟨x,b.endTime⟩).kind.live) :
    ((atCell A ⟨x,b.endTime⟩).kind = .germ ∧
      (ageAt A ⟨x,b.endTime⟩).val ≤ stopAt s + splitYears) ∨
    (atCell A ⟨x,b.endTime⟩).kind = .member := by
  have a : (b.strip 0).l = b.site 0 := by simp [strip]
  have col := (inside_origin (A := A) (G := b.strip 0) (t := b.endTime)
    h.inner (h.start.trans a.ge)).1
  have lim := within_split h.limit
  have mesh' : mesh s (b.strip 0) x := ⟨l,fits_aligned A e⟩
  rcases b.dichotomy d.table h.test col le_rfl
    (d.table.budget.safeAge (Nat.le_add_right _ _)) lim mesh' e v with y|z
  · exact Or.inl ⟨y.1,y.bound lim⟩
  obtain ⟨_,_,_,_,_,_,_,m,g⟩ := (leftOnly d h.test path w le_rfl z).2
  exact Or.inr (older.member d.table (h.test n le_rfl).width g m)

end Boundary

end
end Gacs.Paper.Gap15
