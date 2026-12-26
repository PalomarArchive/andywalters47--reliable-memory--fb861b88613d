module

public import Gacs.Paper.Gap15.Horizon

/-! G → 15.16. Exclude a late foreign Finish and a negative clock wrap using local writes and the charged time. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D}
    {G : OpenGap} {a b t u : Time} {x : ℤ} {m : ℕ}

/-- Every live nongerm is either a member or an extension. -/
theorem cases_live {k : Kind} (a : k.live) (g : k ≠ .germ) :
    k = .member ∨ extensionKind k := by
  cases k with
  | vac => exact False.elim (a.1 rfl)
  | latent => exact False.elim (a.2 rfl)
  | germ => contradiction
  | member => exact Or.inl rfl
  | channel j => exact Or.inr ⟨j,Or.inl rfl⟩
  | growth j => exact Or.inr ⟨j,Or.inr rfl⟩

namespace Sweep
variable (q : Sweep A G a b)

/-- Following an actual nonliving switch, a new live letter has
to be a legal output of the physical table. -/
theorem legal_after (f : Table A) (l : mesh s G x) (e : q.date x ≤ t) (v : t ≤ b)
    (h : (atCell A ⟨x,t⟩).kind.live) : Twelve.legal (atCell A ⟨x,t⟩).toHead := by
  obtain ⟨_,_,_,g⟩ := q.read l e v h
  exact f.place _ _ g h

/-- The outer-address Finish exception in §15.12(4) cannot
occur following the sweep. A foreign extension would have to
reach the age of a cut inside the time budget. -/
theorem stable_base (f : Table A) (l : mesh s G x) (e : q.date x ≤ u) (v : u ≤ b)
    (d : byTime s a u m) (room : stopAt s+m < s.U-1)
    (g : producedAt A x u t) (j : (atCell A ⟨x,u⟩).kind.live)
    (h : (atCell A ⟨x,t⟩).kind.live) :
    baseAt A ⟨x,u⟩ = baseAt A ⟨x,t⟩ := by
  by_contra y
  have w := f.switch _ _ (Table.vertical g j h)
  obtain ⟨r,k,outer,_,_⟩ := changed_origin (atCell A ⟨x,u⟩) (atCell A ⟨x,t⟩) x h w y
  rcases cases_live j k with mem|ext
  · exact outer ((inner_iff x _).mp ((placed x _ (q.legal_after f l e v j)).1 mem))
  have a₀ := q.outside f l e v d j ext
  have z : (ageAt A ⟨x,u⟩).val = s.U-1 := r.1
  exact (a₀.trans_lt room).ne z

end Sweep

/-- With the same quarter-period budget, a young germ remains
a germ through a vertical step and gets at most one tick older. -/
theorem Table.young (f : Table A) (g : producedAt A x u t)
    (j : (atCell A ⟨x,u⟩).kind.live) (h : (atCell A ⟨x,t⟩).kind.live)
    (room : m < s.U-1)
    (a : (atCell A ⟨x,u⟩).kind = .germ ∧ (ageAt A ⟨x,u⟩).val ≤ m) :
    (atCell A ⟨x,t⟩).kind = .germ ∧ (ageAt A ⟨x,t⟩).val ≤ m+1 := by
  have p := Table.vertical g j h
  have ng : (atCell A ⟨x,u⟩).kind ≠ .member := by rw [a.1]; decide
  have b₀ : (ageAt A ⟨x,t⟩).val ≤ (ageAt A ⟨x,u⟩).val+1 := f.unit p ng
  refine ⟨?_,b₀.trans (Nat.succ_le_succ a.2)⟩
  rcases f.switch _ _ p with o|o
  · exact o.1.symm.trans a.1
  have d : (ageAt A ⟨x,u⟩).val = s.U-1 := o.1
  exact False.elim ((a.2.trans_lt room).ne d)

end
end Gacs.Paper.Gap15
