module

public import Gacs.Paper.Gap15.Backtrack
public import Gacs.Paper.Gap15.Kin

/-! G → 15.16. Derive the count at the next outward read across an excursion and justify the order of those reads. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D}
    {x : ℤ} {a b u t : Time} {p : Fields A} {j : Bool}

/-- Retain the count to an arbitrary later donor read.
The read itself need not be a switching instant. -/
theorem Fields.Watch.count (w : p.Watch x a b) (h : a ≤ b)
    (z : switch A.h x a) :
    (p.repair (A.h x b)).healing = (p.repair (A.h x a)).healing := by
  obtain ⟨v,l,e,t₀,k⟩ := latest w.regular w.finite x b
  have c : p.Watch x a v :=
    ⟨w.regular,w.finite,w.high,w.test,w.law,w.saved,
      fun _ g => w.bright _ ⟨g.1,g.2.trans l⟩,
      fun _ g => w.guard _ ⟨g.1,g.2.trans l⟩,
      fun _ g => w.support _ ⟨g.1,g.2.trans_le l⟩⟩
  obtain ⟨v₀⟩ := c.sample (k _ h z) z e
  have y := v₀.retained v₀.n le_rfl
  rw [(v₀.state v₀.n).1,v₀.last,(v₀.state 0).1,v₀.first] at y
  rw [t₀]
  exact y

/-- The latent interval before a member installation
precludes any surviving donor read in the previous life.
This justifies the order of nested reads without assuming
anything about their clock phases. -/
theorem Ingress.earlier (e : Ingress A x u t j)
    (old : u < t) (late : t ≤ b)
    (survives : ∀ v ∈ Set.Icc a b, (atCell A ⟨x,v⟩).kind.live) : t ≤ a := by
  by_contra! h
  obtain ⟨v,i,r⟩ := exists_between (max_lt h old)
  have k := survives v ⟨((le_max_left _ _).trans i.le),r.le.trans late⟩
  have y := e.explainsAt
  have latent : (A.F (A.h x u)).kind = .latent := (explained _ _ _ _ y).2.2.2.2.2.2
  have q : (A.F (A.h x v)).kind.live := k
  rw [e.2.2.2 _ ⟨(le_max_right _ _).trans i.le,r⟩] at q
  exact q.2 latent

end
end Gacs.Paper.Gap15
