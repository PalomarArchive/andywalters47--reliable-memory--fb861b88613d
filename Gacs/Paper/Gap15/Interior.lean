module

public import Gacs.Paper.Gap15.Source

/-! G → 15.17 and 16.1. Match the charged opening to the exact physical geometry of 15.9. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D}
    {G : OpenGap} {t : Time} {m : ℕ}

/-- The part of Definition 15.9 needed by live traceback on
p.158. Interior and width are physical. The proof keeps the age
bound explicit because the charged split interval changed. -/
structure Opening (A : Scene s S D) (G : OpenGap) (t : Time) (m : ℕ) : Prop where
  spaced : wellSpaced A.M.B G
  wide : (gapLB paidIsland:ℤ)*A.M.B ≤ Fifteen.width A.M.B G
  members : interior A G t
  age : ∀ x, inside G x → fitsRight A G ⟨x,t⟩ → (atCell A ⟨x,t⟩).kind.live →
    (atCell A ⟨x,t⟩).kind = .germ ∧ (ageAt A ⟨x,t⟩).val ≤ m

/-- An aligned right endpoint in its originating colony, with
the left cut no further out than the origin, pins all intermediate
positions to ordinary nonnegative colony indices. -/
theorem inside_origin (e : innerAddr s (addrAt A (rightPoint G t)))
    (l : baseAt A (rightPoint G t) ≤ G.l) :
    internal s G (baseAt A (rightPoint G t)) ∧ interior A G t := by
  let p := rightPoint G t
  have pos : (0:ℤ) < s.B := by exact_mod_cast (limits s).2.1
  have eq : baseAt A p = G.r-addrAt A p*s.B := rfl
  have u : internal s G (baseAt A p) := by
    intro x h
    obtain ⟨⟨x₀,x₁⟩,j,h⟩ := h
    have h' : x = baseAt A p + (addrAt A p-j)*s.B := by
      rw [eq,sub_mul,←mul_comm (s.B:ℤ) j]
      omega
    have n : 0 < addrAt A p-j := by
      have m : baseAt A p < x := l.trans_lt x₀
      rw [h'] at m
      exact pos_of_mul_pos_left (by omega) pos.le
    have q : 0 < j := pos_of_mul_pos_right (h ▸ sub_pos.mpr x₁) pos.le
    have o : addrAt A p < s.Q := e.2
    refine ⟨(addrAt A p-j).toNat,by omega,?_⟩
    rw [Int.toNat_of_nonneg n.le]
    exact h'
  refine ⟨u,?_⟩
  intro x h i
  have c : colonyAt A p = baseAt A p := (inner_iff _ _).mpr e
  change ∃ j : ℕ, j < s.Q ∧ x = colonyAt A p + j*(s.B:ℤ)
  rw [c]
  exact u _ ⟨h,i⟩

/-- The all-present version follows with a separate check on
aligned, traceable dormant records. This check is unnecessary for
the live path argument and is not implicit in an opening. -/
theorem Opening.present (h : Opening A G t m)
    (l : ∀ x, relevant A G ⟨x,t⟩ → (atCell A ⟨x,t⟩).kind.live) :
    rightGap A G t ∧ rightAge A G t ≤ m ∧ largeInterior A paidIsland G t := by
  have u : rightGap A G t := ⟨h.spaced,fun x b => (h.age x b.1 b.2.1 (l x b)).1⟩
  exact ⟨u,(right_age_le A).mpr fun x g _ => (h.age x g.1 g.2.1 (l x g)).2,
    G,le_rfl,le_rfl,u,h.members,h.wide⟩

end
end Gacs.Paper.Gap15
