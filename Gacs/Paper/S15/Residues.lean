module

public import Gacs.Paper.S15.Indices

/-! One implication used on p.154. Any
intersection forces equal lattice residues for
the entire paths, independent of the times and
of how a later splice would be justified. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {p q u v a : Event} {ps qs : List Event}

/-- Every site visited on a path differs
from the initial position by a multiple of B. -/
theorem residue (h : path A p ps u) (e : through p ps a) :
    (A.M.B:ℤ) ∣ a.x-p.x := by
  induction h with
  | nil =>
    change a = _ at e
    rw [e]; simp
  | step k _ ih =>
    rcases e with m|m
    · rw [m.1]; simp
    simpa using dvd_add (ih m) (aligned_link A k)

/-- Two paths meeting in the sense of 15.3
necessarily started on one physical grid. -/
theorem meeting_grid (h : path A p ps u) (g : path A q qs v)
    (e : meeting p ps q qs) : (A.M.B:ℤ) ∣ q.x-p.x := by
  obtain ⟨b,z⟩ := e
  obtain ⟨m,n⟩ : through p ps b ∧ through q qs b := by
    rcases z with ⟨k,j⟩|⟨k,j⟩
    · exact ⟨vertex_on A h k,j⟩
    exact ⟨j,vertex_on A g k⟩
  simpa using dvd_sub (residue A h m) (residue A g n)

/-- The grid implication on p.154. Two
cleared paths cannot reverse order if the
starting sites have different offsets. -/
theorem crossing_grid (a : Checks A)
    (h : checked A p ps u) (g : checked A q qs v)
    (l : p.t = q.t) (r : u.t = v.t) (m : p.x ≤ q.x) (e : v.x ≤ u.x) :
    (A.M.B:ℤ) ∣ q.x-p.x :=
  meeting_grid A (checked_path A h) (checked_path A g) (lemma153_clear A a h g l r m e)

end
end Gacs.Paper.Fifteen
