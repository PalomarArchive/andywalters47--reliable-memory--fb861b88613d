module

public import Gacs.Paper.S17.ShortAbsence

/-! G → §19.5. Guarded handover with a lower-clear core now consumes member events at genuine phases and addresses on either side. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

open Fifteen Seventeen.Locus

/-- The member-side alternatives at either disputed pitch.
The failed occupation is included, so the consumer knows
there really is a missing coordinate, not merely an old age. -/
def needsMember {p : Design} {d : ℝ} (j : Stage p d) (a b : Time)
    (o : ℤ) (i : ℕ) (m : ℕ) (t : Time) :=
  ¬atIndex j.r j.h o i t ∧ witnessed j.A a o (Nineteen.place j.s o i) t b m

namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d)

/-- Under the actual 10.16 guard and old enough clock, an
unresolved overlap forces a member event even after deleting
any 1,152 Q upper dwells of extra exceptional dates. The two
sides and their respective actual stamp dates are explicit. -/
theorem forced_member (f : Gap15.funded j.s) (e : Overlap j.r j.h)
    (core : e.directCore x u)
    (dry : Ten.clear j.L.L j.s.next.B j.s.next.high j.h x u false)
    (earliest : 2*j.s.high+spanCost j.s 9999997 ≤ e.old)
    {i k : ℕ} (left : i < j.s.Q) (right : k < j.s.Q)
    (near : |Nineteen.place j.s e.left i-Nineteen.place j.s e.other k| < (j.s.B:ℤ)) :
    ∃ a, 2*j.s.high ≤ a ∧ e.old = a+spanCost j.s 9999997 ∧ e.later ≤ a+reachSpan j.s ∧
      ∀ (m : ℕ) (Z : Set ℝ), volume Z ≤ ENNReal.ofReal (1152*(j.s.Q:ℝ)*j.s.high) →
      ∃ w ∈ dates j.s a, w ∉ Z ∧ w.toNNReal+spanCost j.s 6700000 ≤ e.old ∧
      (needsMember j a e.old e.left i m w.toNNReal ∨ needsMember j a e.later e.other k m w.toNNReal) := by
  obtain ⟨a,warm,beg,span,E,cost,sides⟩ := j.simultaneous f e core dry earliest left right near
  obtain ⟨dx,dy⟩ := e.deep f core dry left right near
  refine ⟨a,warm,beg,span,?_⟩
  intro m Z bill
  let X := shortMiss j e.left i a e.old m
  let Y := shortMiss j e.other k a e.later m
  have hX := j.one_band f (o:=e.left) (a:=a) (b:=e.old)
    ⟨dx,warm,e.order.le.trans span⟩ left m
  have hY := j.one_band f (o:=e.other) (a:=a) (b:=e.later) ⟨dy,warm,span⟩ right m
  have cap : volume (E ∪ X ∪ Y ∪ Z) < volume (dates j.s a) := by
    have q := (measure_union_le E X).trans (add_le_add cost hX)
    have r := (measure_union_le (E ∪ X) Y).trans (add_le_add q hY)
    exact ((measure_union_le _ _).trans (add_le_add r bill)).trans_lt (another_date _ _)
  obtain ⟨w,b,usable⟩ := Set.not_subset.mp (fun sub => cap.not_ge (measure_mono sub))
  obtain ⟨time,either⟩ := sides w b (fun e => usable (.inl (.inl (.inl e))))
  refine ⟨w,b,fun d => usable (.inr d),time,?_⟩
  rcases either m with ⟨absent,actual⟩|⟨absent,actual⟩
  · left
    refine ⟨absent,?_⟩
    exact by_contradiction fun no => usable (.inl (.inl (.inr ⟨b,absent,actual,no⟩)))
  right
  refine ⟨absent,?_⟩
  exact by_contradiction fun no => usable (.inl (.inr ⟨b,absent,actual,no⟩))

end Stage

end
end Gacs.Paper.Frontier
