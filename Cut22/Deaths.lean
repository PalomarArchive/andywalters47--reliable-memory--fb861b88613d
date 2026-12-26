module

public import Gacs.Paper.S17Control
public import Gacs.Paper.Gap15.Broken
public import Gacs.Paper.Gap15.Backward
public import Cut22.Calls

/-! A member of a real history dies away from the cut only after a read which had no linked member on one of its
inner sides. -/

@[expose] public section

namespace Gacs.Paper.Contested
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {dir : Bool} {u t : Time}

/-- A linked member at one pitch with nothing in between supports the reader. -/
theorem supports_of (pair : j.contact x dir u) (m : member j.A (Gap15.near j.A x dir) u)
    (clear : ¬shadow j.A x dir u) : supportsAt (Seventeen.neighborsAt j.A x u) dir := by
  have raw := visiblePair j.ground j.fields pair clear
  have adj : (Gap15.Fields.nearby (A:=j.A) x u).adjacent dir = true := raw.1
  have site := Gap15.contactSite (A:=j.A) adj
  have here := (j.ground.letters _ pair.1).1
  have there := j.ground.letters _ pair.2.1
  have seen : seenLetter j.A.M.L ((Gap15.Fields.nearby (A:=j.A) x u).side dir) := by
    rw [site]; exact there
  have a : (view j.A.M.L j.A.F j.A.M.B (atTime j.A.h u) x).adjacent dir := by
    change (ports j.A.M.L (Gap15.Fields.nearby (A:=j.A) x u)).adjacent dir = true
    simp only [ports]
    rw [ite_eq_left ⟨here,seen⟩]
    exact adj
  have eq := (location j.A.M.L j.A.F a).2.2
  refine ⟨⟨a,?_⟩,fun _ => ?_⟩
  · simp only [Seventeen.neighborsAt,basis,eq]
    exact pair
  · simp only [Seventeen.neighborsAt,basis,eq]
    exact m

/-- The read of a dying member was open on an inner side. -/
theorem death_open (r : PhysicalRead j.A x u t) (m : member j.A x u) (n : ¬member j.A x t)
    (off : ¬Gap15.terminal (j.A.F (j.A.h x u))) :
    ∃ dir, ¬endCell dir (j.A.F (j.A.h x u)).toHead ∧
      (¬j.contact x dir u ∨ ¬member j.A (Gap15.near j.A x dir) u ∨ shadow j.A x dir u) := by
  by_contra! h
  refine n ((Seventeen.actualLives j).stays (atTime j.A.h u) x _ r.called m off fun dir => ?_).1
  by_cases e : endCell dir (j.A.F (j.A.h x u)).toHead
  · exact .inr e
  · obtain ⟨a,b,c⟩ := h dir e
    exact .inl (supports_of a b c)

end
end Gacs.Paper.Contested
