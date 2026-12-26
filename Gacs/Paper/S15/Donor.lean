module

public import Gacs.Paper.S15.Before

/-! Use the donor's actual lifetime, without
adding the intermediate vertices of the replacement
suggested on p.147. The donor stays occupied even
if its age has moved before the recipient changes. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {p q : Event} {t : Time}

structure Checks : Prop extends Ground A where
  ratio : 2*A.M.P.upper ≤ 3*A.M.P.lower
  death : ∃ c : S → Counter p₁, deathCalls A.F c A.M

def watches (i j : Event) :=
  ∀ b, i.t < b → b ≤ j.t → switch A.h i.x b → guard A.M A.h j.x b true

/-- The recipient in a parental link was
occupied before the change. The legal input
would otherwise have to produce a latent state. -/
theorem current_child (a : Ground A) (k : parental A p q) :
    priorSite A q.x q.t := by
  obtain ⟨o,v⟩ := a.letters _ (parent_link A p q k).2.2.2.1
  obtain ⟨_,_,j,_,l,_,z,_⟩ := k
  refine Or.inr ⟨_,l,?_⟩
  by_contra b
  exact v (A.M.rules.latentBirth _ _ z b o)

/-- A non-dying parent cannot have expired
at any time during its link, by 14.6 applied
only at the intervening donor switches. -/
theorem during_parent (a : Checks A) (k : parental A p q) (e : watches A p q)
    (l : p.t ≤ t) (r : t ≤ q.t) : (A.F (A.h p.x t)).kind.live := by
  obtain ⟨c,d⟩ := a.death
  obtain ⟨_,z,j,f,_,_,_,y⟩ := k
  unfold watches at e
  rw [f] at e ⊢
  exact parent_alive A.F c a.tests a.regular.right a.regular.finite
    (fun _ i => (a.letters _ i).1) d a.ratio
    (fun b g m w => e b g (m.trans r) w) l (r.trans z.le) y

/-- The original donor itself is a legal
old position through the entire closed duration
of a parental link. This requires no same-age
assumption on the donor at the later date. -/
theorem prior_parent (a : Checks A) (u : tested A p) (k : parental A p q)
    (e : watches A p q) (h : t ∈ Set.Icc p.t q.t) : priorSite A p.x t := by
  rcases lt_or_eq_of_le h.1 with g|g
  · obtain ⟨z,w,l,d⟩ := prior_at A (x := p.x) a.regular.right a.regular.finite
      (zero_le.trans_lt g)
    obtain ⟨b,i,j⟩ := exists_between (max_lt l g)
    have o := during_parent A a k e ((le_max_right _ _).trans i.le) (j.le.trans h.2)
    rw [d b ((le_max_left _ _).trans_lt i) j] at o
    exact Or.inr ⟨z,⟨w,l,d⟩,(a.letters _ o).1⟩
  rw [← g]
  exact prior_live A a.toGround u (parent_link A p q k).2.2.1

end
end Gacs.Paper.Fifteen
