module

public import Gacs.Paper.S17.CloseStarts
public import Gacs.Paper.S17.SearchDates

/-! G → §19.5. An actual guarded two-stamp conflict forces the same localized exposure or exceptional ancestry alternatives on a large common set of dates. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

open Fifteen Seventeen.Locus

/-- Any selected pair of coordinates less than one pitch
apart fails on at least one side at every available sample. -/
def clashSide {p : Design} {d : ℝ} (j : Stage p d) (e : Overlap j.r j.h)
    (i k : ℕ) (a w : Time) (m : ℕ) :=
  (¬atIndex j.r j.h e.left i w ∧
    decision j.A a e.left (Nineteen.place j.s e.left i) w e.old m) ∨
  (¬atIndex j.r j.h e.other k w ∧
    decision j.A a e.other (Nineteen.place j.s e.other k) w e.later m)

namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d)

/-- All occupied overlap and time information comes from the
actual two dates. One may still delete two more §16.3 bills
and find a sample, as quantified by room_receipts. -/
theorem simultaneous (f : Gap15.funded j.s) (e : Overlap j.r j.h)
    (core : e.directCore x u)
    (dry : Ten.clear j.L.L j.s.next.B j.s.next.high j.h x u false)
    (earliest : 2*j.s.high+spanCost j.s 9999997 ≤ e.old)
    {i k : ℕ} (left : i < j.s.Q) (right : k < j.s.Q)
    (near : |Nineteen.place j.s e.left i-Nineteen.place j.s e.other k| < (j.s.B:ℤ)) :
    ∃ a, 2*j.s.high ≤ a ∧ e.old = a+spanCost j.s 9999997 ∧ e.later ≤ a+reachSpan j.s ∧
      ∃ E : Set ℝ, volume E ≤ ENNReal.ofReal (2*((j.s.Q:ℝ)*j.s.high/25)) ∧
      ∀ w ∈ dates j.s a, w ∉ E →
        (w:ℝ).toNNReal+spanCost j.s 6700000 ≤ e.old ∧
        ∀ m, clashSide j e i k a w.toNNReal m := by
  obtain ⟨a,warm,beg,span⟩ := search_range earliest (e.before.trans_lt e.recent)
  have le₀ : a ≤ e.old := by rw [beg]; exact le_self_add
  have early := e.order.le
  obtain ⟨dx,dy⟩ := e.deep f core dry left right near
  obtain ⟨X,capX,obsX⟩ := j.sample f left e.earlierRow.2.2 ⟨dx,warm,early.trans span⟩ le₀
  obtain ⟨Y,capY,obsY⟩ := j.sample f right e.otherRow.2.2 ⟨dy,warm,span⟩ (le₀.trans early)
  refine ⟨a,warm,beg,span,X ∪ Y,?_,?_⟩
  · refine (measure_union_le _ _).trans ((add_le_add capX capY).trans ?_)
    rw [two_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
  intro w cost good
  obtain ⟨tx,margin⟩ := within_dates cost beg.ge
  have ty := (within_dates cost (beg.ge.trans early)).1
  have w₀ : 0 ≤ w := (by positivity : 0 ≤ (a:ℝ)+spanCost j.s 3200000).trans cost.1.le
  have w' : (w.toNNReal:ℝ) ∉ X ∪ Y := by rwa [Real.coe_toNNReal _ w₀]
  refine ⟨margin,fun m => ?_⟩
  by_cases yes : atIndex j.r j.h e.left i w.toNNReal
  · have no := clash j.ok.1.1 e.apart near yes
    exact Or.inr ⟨no,(obsY _ ty (fun v => w' (Or.inr v)) m).resolve_left no⟩
  exact Or.inl ⟨yes,(obsX _ tx (fun v => w' (Or.inl v)) m).resolve_left yes⟩

end Stage

end
end Gacs.Paper.Frontier
