module

public import Gacs.Paper.S14.Accept

/-! The first germ at p.134. These are guards and
one-call consequences without any assumption on the
initial size, marked ends or random bits. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)

variable {s : Level} (u : Input (Sprout s)) (x : Sprout s) (r : Time) (j : Bool)

/-- With two latent ports masked as in C10.10,
an immediate germ at the center cannot be explained
as an animation by Adapt. This distinguishes the
startup instruction from the parental operation. -/
theorem unparented_start {A D : Type} (L : Ten.Alphabet A D)
    (a : Input A) (v : ∀ i, a.side i ∈ L.latent)
    (p : (onActors u).adjacent = (ports L a).adjacent) :
    adapt (onActors u) j ≠ .animate := by
  intro h
  have z := ((animate_iff _ _).mp h).2.2
  rw [p,(hidden L a j (Or.inr (v j))).2] at z
  contradiction

/-- Under the written computation of G-size, a
singleton with both ends known can never make the
outward offer, even with unrestricted age fields. -/
theorem zero_offer (m : (x.size.val:ℤ) = measureSize x.ends)
    (k : ∀ i, x.ends i = x.addr) : gOffer x r j ≠ some .germ := by
  rw [(measured_singleton _ _ k).1] at m
  intro h
  have w := ((g_offer _ _ _).mp h).2.2.2.2.2.2.2
  have l : 0 ≤ centerDist x.toCell := abs_nonneg _
  omega

/-- When the recorded addresses are exact and
ordered, and the two p.135 assignments have taken
effect, the right side never offers a germ. -/
theorem no_right (m : (x.size.val:ℤ) = measureSize x.ends)
    (d : x.dir = chooseDir x.ends) : gOffer x r true ≠ some .germ := by
  intro h
  have w := ((g_offer _ _ _).mp h).2.2.2.2.2.2
  have e := (argmin x.ends).1.mp (d.symm.trans w.1.symm)
  unfold measureSize at m
  have l : 0 ≤ centerDist x.toCell := abs_nonneg _
  omega

/-- Even with arbitrary stored sizes, direction,
endpoints and stage dates, every outgoing Germ
proposal requires an age of at least 21. -/
theorem waiting (h : gOffer x r j = some .germ) : 21 ≤ x.age.val := by
  obtain ⟨_,_,⟨⟨a,_⟩,_⟩,_,_,_,_,z⟩ := (g_offer _ _ _).mp h
  have p : 0 ≤ centerDist x.toCell := abs_nonneg _
  have e := (stage_positive x.size (by omega)).1
  omega

/-- No two centered germs can be siblings in
the same period or across a cut. -/
theorem two_centers {a b : Cell s} (f : a.addr.val = center s)
    (g : b.addr.val = center s) : ¬siblings a b j := by
  intro h
  have w := (link_facts _ _ _ h).1
  simp [consistentTime,common,straddle,ahead,centerDist,f,g] at w

/-- Without a sibling on one side, the fresh
center at address Q/2 is already a Purge target
on that side. The depth values do not matter. -/
theorem center_purge (a : u.center.kind = .germ)
    (b : u.center.addr.val = center s)
    (c : (u.side j).addr.val = center s) :
    purgeGuard (basis (onActors u)) u.center.depth j := by
  refine ⟨⟨?_,fun p => two_centers j b c p.2,?_⟩,Or.inr (Or.inl ?_)⟩
  · simp [basis,onActors,Kind.live,a]
  · simp [legitimate,basis,onActors,a,Kind.extension,outward,b]
  · simp [basis,onActors,a]

end
end Gacs.Paper.Fourteen
