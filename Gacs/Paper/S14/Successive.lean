module

public import Gacs.Paper.S14.OneSide

/-! One local handoff from the preceding growth
phase to an actual offer by the next phase. The
hypotheses separate the evolution of the block,
the age interval and the preservation of the fields
from these computation and guard conclusions. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {a : Reading s S D}
  (r : Time) (e : Ends s) (j : Bool) (n : ℕ)

/-- A one-sided sequence gives the next size
bound required to pay for both communication passes.
At any subsequent size commit, one site's half
interval of advances suffices to give the right
size, bit and chosen side. -/
theorem paid_commit (h : coversCenter e) (z : Added r e j n a.e)
    (k : Computing a) (c : chosen a)
    (i : ℤ) (l : i ∈ block a) (w : S → Counter p₁) (m : onlyMarch a i w)
    (ratio : 2*a.M.P.upper ≤ 3*a.M.P.lower) {t : Time} (t₀ : t ∈ era a)
    (age : (output a i a.start).age.val + s.plan.R*(report e).val/20 ≤
      (output a i t).age.val)
    (p : ℤ) (f : p ∈ block a) (y : Age s) (g : records (output a p t) y) :
    recordSize (output a p t) y = report a.e ∧ agreeAt a p t ∧
      (report a.e).val = (report e).val + n := by
  obtain ⟨len,sm,_⟩ := next_size r e j h n z
  obtain ⟨d,b,_⟩ := half_computation k i w c l m ratio t₀ (report e) sm age p f
  exact ⟨by rw [recordSize,ite_eq_left g,b],d,len⟩

/-- At the computed end, preserving that direction
and the committed size into a middle age of the stage
gives an actual Germ proposal. It also satisfies the
corresponding local passive age test. Neither receipt
nor defeat of the next rival follows from this proof. -/
theorem next_proposal {g : Ends s} (h : coversCenter e) (z : Added r e j n g)
    (ratio : r ≤ 3/2) (room : 75*(p₂+1) ≤ s.plan.R)
    (b : ¬(finished g false ∧ finished g true))
    (x : Sprout s) (q : x.kind = .germ) (p : x.addr = g (shorter g))
    (d : x.dir = shorter g) (v : x.size = report g)
    (m : x.stageEnd = stageUntil x.stageStart (report e))
    (l : 10*x.stageStart.val + 2*(s.plan.R*(report e).val) ≤ 10*x.age.val)
    (u : 10*x.age.val < 10*x.stageStart.val + 8*(s.plan.R*(report e).val))
    (t : x.age.val < s.stop) :
    armIntent x r (shorter g) = some .germ ∧ yieldWindow x r := by
  have c := (one_side r e j h n z).2.2.1
  have y : (g (shorter g)).val ∈ Set.Icc (g false).val (g true).val := by
    unfold coversCenter at c
    cases shorter g <;> rw [Set.mem_Icc] <;> omega
  have f : centerDist x.toCell ≤ x.size.val := by
    unfold centerDist
    rw [p,v]
    exact (shorter_than g c _ y).le
  have small := (next_size r e j h n z).2.1
  have z' := scheduled_window x r (report e) ratio room f m (v ▸ small) l u
  exact ⟨end_intent _ _ _ g c b rfl p q d v z'.1 t,z'.2⟩

end
end Gacs.Paper.Fourteen
