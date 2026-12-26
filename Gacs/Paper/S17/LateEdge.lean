module

public import Gacs.Paper.S17.LocalEdge

/-! G → F. After clipping only the actual charged exceptions every late guarded overlap without lower damage forces a genuine exposed edge. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

open Fifteen Seventeen.Locus
namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d)

/-- Every late case of the guarded direct-core handover on the
actual table supplies a true exposed member on one of the two
backward searches. Remove any 1108 Q upper dwells first.
Both the paid-margin trace and the possible reset trace are
retained with their actual receipt path and missing coordinate. -/
theorem forced_edge (f : Gap15.funded j.s) (e : Overlap j.r j.h)
    (core : e.directCore x u)
    (dry : Ten.clear j.L.L j.s.next.B j.s.next.high j.h x u false)
    (earliest : 2*j.s.high+spanCost j.s 9999997 ≤ e.old)
    {i k : ℕ} (left : i < j.s.Q) (right : k < j.s.Q)
    (near : |Nineteen.place j.s e.left i-Nineteen.place j.s e.other k| < (j.s.B:ℤ)) :
    ∃ a, 2*j.s.high ≤ a ∧ e.old = a+spanCost j.s 9999997 ∧ e.later ≤ a+reachSpan j.s ∧
      ∀ (m : ℕ) (Z : Set ℝ), volume Z ≤ ENNReal.ofReal (1108*(j.s.Q:ℝ)*j.s.high) →
      ∃ w ∈ dates j.s a, w ∉ Z ∧ w.toNNReal+spanCost j.s 6700000 ≤ e.old ∧
      (residual j e.left i a w.toNNReal e.old m ∨ residual j e.other k a w.toNNReal e.later m) := by
  obtain ⟨a,warm,beg,span,E,cost,sides⟩ := j.simultaneous f e core dry earliest left right near
  obtain ⟨dx,dy⟩ := e.deep f core dry left right near
  refine ⟨a,warm,beg,span,?_⟩
  intro m Z bill
  let X := initialEdge j e.left i a e.old m
  let Y := initialEdge j e.other k a e.later m
  have hX := j.first_band f (o:=e.left) (a:=a) (b:=e.old)
    ⟨dx,warm,e.order.le.trans span⟩ left beg.ge m
  have hY := j.first_band f (o:=e.other) (a:=a) (b:=e.later)
    ⟨dy,warm,span⟩ right (beg.ge.trans e.order.le) m
  have cap : volume (E ∪ X ∪ Y ∪ Z) < volume (dates j.s a) := by
    have q := (measure_union_le E X).trans (add_le_add cost hX)
    have r := (measure_union_le (E ∪ X) Y).trans (add_le_add q hY)
    exact ((measure_union_le _ _).trans (add_le_add r bill)).trans_lt (reserve_edge _ _)
  obtain ⟨w,b,usable⟩ := Set.not_subset.mp (fun sub => cap.not_ge (measure_mono sub))
  obtain ⟨time,either⟩ := sides w b (fun e => usable (.inl (.inl (.inl e))))
  refine ⟨w,b,fun d => usable (.inr d),time,?_⟩
  rcases either m with ⟨absent,actual⟩|⟨absent,actual⟩
  · exact Or.inl (by_contradiction fun no => usable (.inl (.inl (.inr ⟨b,absent,actual,no⟩))))
  exact Or.inr (by_contradiction fun no => usable (.inl (.inr ⟨b,absent,actual,no⟩)))

end Stage

end
end Gacs.Paper.Frontier
