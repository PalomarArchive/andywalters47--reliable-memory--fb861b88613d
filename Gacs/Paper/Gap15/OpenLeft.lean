module

public import Gacs.Paper.Gap15.Left

/-! G → 15.17 and 16.1. An actual internal gap from the weak boundary, including activation and all rival germ checks. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Fields A}
    {n : ℕ}

namespace Boundary
variable {b : Boundary p n}

/-- The spatial exit test itself supplies the entire required
width before any opposing occupancy is considered. -/
theorem Exit.broad (h : b.Exit 0) :
    (gapLB paidIsland:ℤ) + 1 ≤ b.shift n-0 := by
  have u := h.endPoint.elim id (fun w => b.late le_rfl w)
  have p : gapLB paidIsland+1 ≤ radius := by decide
  rw [sub_zero]
  exact le_trans (by exact_mod_cast p) u

/-- An internal, oriented version of Lemma 15.16. At the
first time or space exit the full gap opens if the fixed
endpoint lies to the left of the central repair allowance.
The age covers pre-existing rival germs, with its cost
paid separately by the shrink margin. No opposing-path
bound, grantor survival or gap-occupancy premise is used. -/
theorem openLeft (d : Protocol p) (h : b.Exit 0)
    (path : b.Moving) (w : b.Rival 0)
    (left : b.site 0 < b.baseHere 0+(center s-(delta:ℤ))*s.B) :
    Opening A (b.strip 0) b.endTime (stopAt s + splitYears) := by
  have q := h.test n le_rfl
  obtain ⟨t,g⟩ := b.size h.broad
  have rem : (b.strip 0).l = b.site 0 := by simp [strip]
  obtain ⟨col,inter⟩ := inside_origin (A := A) (G := b.strip 0) (t := b.endTime)
    h.inner (h.start.trans rem.ge)
  have lim := within_split h.limit
  refine ⟨by rw [q.width]; exact t,by rw [q.width]; exact g,inter,?_⟩
  intro x loc eq alive
  have mesh' : mesh s (b.strip 0) x := ⟨loc,fits_aligned A eq⟩
  have old := b.dichotomy d.table h.test col le_rfl
    (d.table.budget.safeAge (Nat.le_add_right _ _)) lim mesh' eq alive
  rcases old with young|bad
  · exact ⟨young.1,young.bound lim⟩
  have z := (leftOnly d h.test path w le_rfl bad).1
  exact False.elim (left.not_ge (z.trans rem.le))

end Boundary

end
end Gacs.Paper.Gap15
