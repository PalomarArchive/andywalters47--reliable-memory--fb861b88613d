module

public import Gacs.Paper.Gap15.ShortLoss

/-! G, §15.16. Locate the physical start of a surviving opposing member's present life. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Fields A}
    {n : ℕ} {b : Boundary p n}

variable {x o : ℤ} {a t : Time}

/-- Last entry into a predicate on an actual column. Take the
first switch of the uninterrupted suffix ending at t. This also
works for several returns to exactly the same stored letter. -/
theorem enters {h : History ℤ S} (r : rightConstant h) (f : finiteSwitches h)
    (P : S → Prop) (z : switch h x a) (l : a ≤ t)
    (bad : ¬P (h x a)) (good : P (h x t)) :
    ∃ u v, a ≤ u ∧ switch h x u ∧ Seven.nextSwitch h x u v ∧
      v ≤ t ∧ ¬P (h x u) ∧ ∀ w ∈ Set.Icc v t, P (h x w) := by
  let E := {i | a ≤ i ∧ i ≤ t ∧ switch h x i ∧ ∀ w ∈ Set.Icc i t, P (h x w)}
  have sz : E.Finite := (f x t).subset (fun _ h => ⟨h.2.1,h.2.2.1⟩)
  have ne : sz.toFinset.Nonempty := by
    obtain ⟨u,k,c,e,m⟩ := latest r f x t
    refine ⟨u,sz.mem_toFinset.mpr ⟨m a l z,k,c,?_⟩⟩
    intro w d
    have y : h x w = h x t := by
      rw [e]
      by_contra u₀
      obtain ⟨q,a₀,b₀,d₀⟩ := change_between r d.1 u₀
      exact a₀.not_ge (m q (b₀.trans d.2) d₀)
    rwa [y]
  let v := sz.toFinset.min' ne
  have v₀ : v ∈ E := sz.mem_toFinset.mp (Finset.min'_mem _ ne)
  obtain ⟨b₀,b₁,sw,suffix⟩ := v₀
  have av := lt_of_le_of_ne b₀ (fun e => bad (suffix _ ⟨e.ge,l⟩))
  obtain ⟨u,sw₀,order,before⟩ := prior f (zero_le.trans_lt av) sw
  have start' := before _ av z
  refine ⟨u,v,start',sw₀,order,b₁,?_,suffix⟩
  intro old
  apply order.1.not_ge
  refine Finset.min'_le _ _ (sz.mem_toFinset.mpr ⟨start',order.1.le.trans b₁,sw₀,?_⟩)
  intro w d
  rcases le_or_gt v w with c|c
  · exact suffix _ ⟨c,d.2⟩
  rwa [throughout r order d.1 c]

/-- The predicate for the member's entire last life includes
the raw origin, which need not be constant for other kinds. -/
def memberLetter (A : Scene s S D) (o x : ℤ) (v : S) :=
  x - (A.F v).addr.val*s.B = o ∧ (A.F v).kind = .member

/-- A matching survivor after a death has a first switch
for its current uninterrupted membership of that origin. -/
theorem Sweep.incoming {G : OpenGap} {T : Time} (w : Sweep A G a T)
    (l : mesh s G x) (h : w.date x ≤ t) (k : belonging A o x t) :
    ∃ u v, w.date x ≤ u ∧ switch A.h x u ∧ Seven.nextSwitch A.h x u v ∧
      v ≤ t ∧ ¬belonging A o x u ∧ ∀ j ∈ Set.Icc v t, belonging A o x j := by
  obtain ⟨_,_,s₀,m⟩ := w.stamp _ l
  have notMember : ¬memberLetter A o x (A.h x (w.date x)) := by
    intro e
    apply m
    have eq : (atCell A ⟨x,w.date x⟩).kind = .member := e.2
    rw [eq]; trivial
  exact enters w.ground.regular.right w.ground.regular.finite
    (memberLetter A o x) s₀ h notMember k

end
end Gacs.Paper.Gap15
