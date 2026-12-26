module

public import Gacs.Paper.S14.Safe

/-! The death part of 14.6 under explicit
neighborhood and timer hypotheses. The two
observations need not be simultaneous. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Rob)

variable {s : Level} {S D : Type} {M : Rob S D} {h : History ℤ S}
    {x : ℤ} {v t : Time} {j : Bool}

/-- At the chosen constants, three upper periods
are still much shorter than one Die phase. -/
theorem soon (q : 2*M.P.upper ≤ 3*M.P.lower) : 3*M.P.upper ≤ p₁*M.P.lower := by
  calc
    _ ≤ 4*M.P.upper := mul_le_mul_of_nonneg_right (by norm_num) zero_le
    _ = 2*M.P.upper+2*M.P.upper := by ring
    _ ≤ 3*M.P.lower+3*M.P.lower := add_le_add q q
    _ = 6*M.P.lower := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num [p₁,p₀]) zero_le

variable (F : S → Actor s) (c : S → Counter p₁)

/-- A real animation uses a live non-dying
parent at its read. Under 14.2 on one timer, the
period ratio, and the indicated clean rectangles the
parent stays live through three upper periods from
that read. No initial timer value is assumed. -/
theorem parent_alive (p : passed M h) (r : rightConstant h) (f : finiteSwitches h)
    (live : ∀ z, (F z).kind.live → M.L.present z) (rule : deathCalls F c M)
    (q : 2*M.P.upper ≤ 3*M.P.lower)
    (g : ∀ b, t < b → b ≤ v → switch h (Ten.shift x j M.B) b → guard M h x b true)
    (l : t ≤ v) (k : v ≤ t+3*M.P.upper)
    {a : Cell s} {caller : Bool → Kind → Prop}
    (o : parent (view M.L F M.B (atTime h t) x) a caller j) :
    (F (h (Ten.shift x j M.B) v)).kind.live := by
  obtain ⟨_,s',_,_,b,_⟩ := parent_site _ _ o
  refine safe F c p r f live rule (by decide) ?_
    (unannounced F c (by decide) s'.2.1 b) l
      (k.trans (add_le_add_right (soon q) _))
  intro a' y z m
  refine ⟨x,?_,g _ y z m⟩
  cases j <;> simp [Ten.shift]

/-- The child stays a sibling at the time of
animation if only the nearer parent's age moved,
by at most one unwrapped step. The nongerm Growth
permission is tested again at the later state. -/
theorem advance {old parent' a : Cell s}
    (w : sameWork a old j) (v : old.age = a.age) (x' : old.color = a.color)
    (g : old.kind ≠ .germ) (near : ahead old a)
    (m : parent'.addr = old.addr) (k : parent'.kind = old.kind)
    (c' : parent'.color = old.color)
    (u : old.age.val ≤ parent'.age.val) (l : parent'.age.val ≤ old.age.val+1)
    (h : a.kind.live) (b : old.kind.live)
    (gr : growthLink parent' a (!j))
    (tone : a.kind = .member → old.dominant = parent'.dominant) :
    siblings a parent' j := by
  have d : a.kind ≠ .germ := fun p => g (w.2.2.1.mp p)
  refine ⟨h,k.symm ▸ b,Or.inl ⟨Or.inr ⟨?_,?_⟩,?_,?_,?_,gr⟩,?_,fun p => False.elim (d p)⟩
  · simpa [ahead,centerDist,m] using near
  · rw [v] at u l
    exact ⟨u,l⟩
  · rw [m,w.2.1]
  · simp [k,d,g]
  · constructor
    · intro a' b'
      rw [k] at b'
      have oldLink := w.2.2.2.1.1 a' b'
      exact ⟨oldLink.1,oldLink.2.trans (tone a')⟩
    intro arm other
    have pair := gr.2 other arm
    exact ⟨pair.1.symm,pair.2.symm⟩
  · exact (c'.trans x').symm

/-- Right constancy extends any sibling relation
valid at t over a strictly positive interval after t. -/
theorem after_animation (r : rightConstant h)
    (a : siblings (F (h x t)).toCell (F (h (Ten.shift x j s.B) t)).toCell j) :
    ∃ v > t, ∀ u ∈ Set.Ico t v,
      siblings (F (h x u)).toCell (F (h (Ten.shift x j s.B) u)).toCell j := by
  obtain ⟨b,l,d⟩ := r x t
  obtain ⟨a',k,z⟩ := r (Ten.shift x j s.B) t
  refine ⟨min b a',lt_min l k,fun u e => ?_⟩
  rw [d _ e.1 (lt_min_iff.mp e.2).1,z _ e.1 (lt_min_iff.mp e.2).2]
  exact a

end
end Gacs.Paper.Fourteen
