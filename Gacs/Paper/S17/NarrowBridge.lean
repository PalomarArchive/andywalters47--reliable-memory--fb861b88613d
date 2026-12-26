module

public import Gacs.Paper.S17.LateEdge
public import Gacs.Paper.S17.FromBond

/-! G → F. The late §19.5 conflict uses only one disputed pitch from each body and the two §16.1 paths supporting it. -/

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

/-- The interior obstruction needed from the §15.17 backward
walk and §15.16 forward clearance. Only one supported ancestor
with a paid margin at the edge is at issue, in a clean lower band. -/
def PaidInterior (m : ℕ) :=
  ∀ (o : ℤ) (i : ℕ) (a t b : Time), i < j.s.Q →
    Search j.s j.L j.h (Nineteen.place j.s o i) a b → cohort j.r j.h o b →
    t+spanCost j.s 6700000 ≤ b → Internal j.s a t b →
    ¬atIndex j.r j.h o i t → ∀ e : Pursuit j.A o (Nineteen.place j.s o i) a t b,
      away (atCell j.A ⟨e.edge,t⟩) m → False

/-- Count an exceptional date only if there really was a
failed address, an exposed edge, a path from an anchor to
the stamp, and inadequate margin on that very edge. -/
def resetTimes (o : ℤ) (i : ℕ) (a b : Time) (m : ℕ) : Set ℝ :=
  {w | w ∈ dates j.s a ∧ ¬atIndex j.r j.h o i w.toNNReal ∧
    ∃ e : Pursuit j.A o (Nineteen.place j.s o i) a w.toNNReal b,
      ¬away (atCell j.A ⟨e.edge,w.toNNReal⟩) m}

/-- Remaining price for §16.3 at a single supported address.
No measurability of the set of pursuers is required. -/
def CutPrice (m : ℕ) :=
  ∀ (o : ℤ) (i : ℕ) (a b : Time), i < j.s.Q →
    Search j.s j.L j.h (Nineteen.place j.s o i) a b → candidate j.r j.h o b →
    j.U.L.present (fromRow j.r j.h o b) → a+spanCost j.s 9999997 ≤ b →
    volume (j.resetTimes o i a b m) ≤ ENNReal.ofReal (554*(j.s.Q:ℝ)*j.s.high)

/-- The paid interior argument leaves only true reset dates. -/
theorem residual_reset {m : ℕ} (g : j.PaidInterior m) {o : ℤ} {i : ℕ}
    (inside : i < j.s.Q) (test : Search j.s j.L j.h (Nineteen.place j.s o i) a b)
    (row : cohort j.r j.h o b) (time : a+spanCost j.s 9999997 ≤ b)
    {w : ℝ} (obs : w ∈ dates j.s a) (bad : residual j o i a w.toNNReal b m) :
    w ∈ j.resetTimes o i a b m := by
  obtain ⟨internal,late⟩ := within_dates obs time
  have paid := g o i _ _ _ inside test row late internal bad.1
  refine ⟨obs,bad.1,?_⟩
  rcases bad.2 with a|⟨e,_⟩
  · obtain ⟨e,yes⟩ := from_anchor a
    exact (paid e yes).elim
  exact ⟨e,paid e⟩

/-- The late clean-core case of the protected §19.5 handover
follows from the charged interior and reset arguments for a
single disputed address per stamp. -/
theorem direct (f : Gap15.funded j.s) {m : ℕ} (g : j.PaidInterior m) (c : j.CutPrice m)
    (e : Overlap j.r j.h) (core : e.directCore x u)
    (dry : Ten.clear j.L.L j.s.next.B j.s.next.high j.h x u false)
    (earliest : 2*j.s.high+spanCost j.s 9999997 ≤ e.old) : False := by
  obtain ⟨i,li,k,lk,near⟩ := crossing_pair e.apart e.distance
  obtain ⟨a,warm,beg,span,hits⟩ := j.forced_edge f e core dry earliest li lk near
  obtain ⟨dx,dy⟩ := e.deep f core dry li lk near
  have ex : Search j.s j.L j.h (Nineteen.place j.s e.left i) a e.old :=
    ⟨dx,warm,e.order.le.trans span⟩
  have ey : Search j.s j.L j.h (Nineteen.place j.s e.other k) a e.later := ⟨dy,warm,span⟩
  have lx := c _ _ _ _ li ex e.earlierRow e.read beg.ge
  have ly := c _ _ _ _ lk ey e.otherRow e.readOther (beg.ge.trans e.order.le)
  have bill := (measure_union_le _ _).trans (add_le_add lx ly)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    show 554*(j.s.Q:ℝ)*j.s.high + 554*j.s.Q*j.s.high =
      1108*j.s.Q*j.s.high by ring] at bill
  obtain ⟨w,date,no,_,miss⟩ := hits m _ bill
  rcases miss with miss|miss
  · exact no (.inl (j.residual_reset g li ex e.earlierRow.2.2 beg.ge date miss))
  exact no (.inr (j.residual_reset g lk ey e.otherRow.2.2 (beg.ge.trans e.order.le) date miss))

end Stage

end
end Gacs.Paper.Frontier
