module

public import Gacs.Paper.S15.Trace

/-! The first part of the Skirting proof
on integer rows. Use the actual footprint of
a failed step. Unknown germ activations are
kept apart from contamination. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {x y : ℤ} {a b m n : ℕ} {ps : List Event}

def cone (i : ℤ) (t : ℕ) (j : ℤ) (u : ℕ) :=
  u ≤ t ∧ |j-i| ≤ ((t-u:ℕ):ℤ)

/-- Traceability includes the current
flag and all direct flags in the indicated
past interval. -/
theorem trace_clean (b : traceable A (tick x n)) : intact A x n := by
  have k := A.M.P.pos.trans_le A.M.P.ordered
  have z : 0 < 4*purgeTime A := by unfold purgeTime tau; positivity
  intro g
  exact b n (lt_add_of_pos_right _ z) le_rfl ⟨x,Ten.center_in A.M.width _ _,g⟩

/-- Every start in the backward scan is
within the exact unit-speed past cone. -/
theorem start_in (h : segment A y m ps x n) : cone x n y m := by
  obtain ⟨_,e,d,_⟩ := h
  exact ⟨by omega,by omega⟩

/-- A mark stopping the scan lies one row
earlier, in the same cone. -/
theorem mark_in (h : segment A y m ps x n) (d : a < m) (k : markBelow A y m) :
    ∃ b ≥ a, ∃ z, m = b+1 ∧ |z-y| ≤ 1 ∧ cone x n z b ∧ ¬ intact A z b := by
  obtain ⟨i,g,z,f,t⟩ := k
  obtain ⟨l,w⟩ := start_in A h
  rw [abs_le] at f w
  exact ⟨i,by omega,z,g,abs_le.mpr f,⟨by omega,by rw [abs_le]; omega⟩,t⟩

/-- The body reaching one isolated area
of damage is no farther than one site away.
No steep path or parent premise is required
in addition to the grid and letter checks. -/
theorem first_area {u v : ℤ} {f : ℕ} (g : Grid A) (r : LetterRules A)
    (k : traceable A (tick x n)) (l : liveAt A x n) (e : a ≤ n)
    (island : ∀ z b, a ≤ b → cone x n z b → ¬intact A z b →
      u ≤ z ∧ z < v ∧ b ≤ f) :
    ∃ m ≥ a, ∃ y ps, segment A y m ps x n ∧
      (stops A a y m ∨ (a < m ∧
        (grown A (tick y m) ∨ (u-1 ≤ y ∧ y ≤ v ∧ m ≤ f+1 ∧ markBelow A y m)))) := by
  obtain ⟨m,i,y,t,c,w⟩ := first_trace A g r (trace_clean A k) l e
  refine ⟨m,i,y,t,c,?_⟩
  rcases w with d|⟨d,j|j⟩
  · exact Or.inl d
  · obtain ⟨b,h,z,o,d',p,q⟩ := mark_in A c d j
    obtain ⟨left,right,up⟩ := island _ _ h p q
    rw [abs_le] at d'
    exact Or.inr ⟨d,Or.inr ⟨by omega,by omega,by omega,j⟩⟩
  exact Or.inr ⟨d,Or.inl j⟩

/-- If the cone has neither damage nor
any nonsource germ activation, the full trace
is steep, ending at the requested date or a
genuine first germ of p.134. -/
theorem clear_trace (g : Grid A) (r : LetterRules A) (l : liveAt A x n) (e : a ≤ n)
    (clean : ∀ z b, a ≤ b → cone x n z b → intact A z b)
    (noGrowth : ∀ z b, a < b → cone x n z b → ¬grown A (tick z b)) :
    ∃ m ≥ a, ∃ y ps, segment A y m ps x n ∧ stops A a y m := by
  have k : intact A x n := clean _ _ e ⟨le_rfl,by simp⟩
  obtain ⟨m,i,y,t,c,w⟩ := first_trace A g r k l e
  refine ⟨m,i,y,t,c,?_⟩
  rcases w with d|⟨d,j|j⟩
  · exact d
  · obtain ⟨b,h,z,_,_,p,q⟩ := mark_in A c d j
    exact False.elim (q (clean _ _ h p))
  exact False.elim (noGrowth _ _ d (start_in A c) j)

end
end Gacs.Paper.Fifteen
