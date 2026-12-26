module

public import Gacs.Paper.S17.RidgeActivate

/-! §17.2. The positive-load suffix of a previously clean pitch. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}
variable {u : Time}

/-- Positive Healing in the actual view means that the cell
is live. Dormant and vacant symbols have no such field. -/
theorem loaded_live (g : 0 < (j.fields.repair (j.h x t)).healing.val) :
    (j.A.F (j.h x t)).kind.live := by
  change (j.cell (j.h x t)).2.kind.live
  by_contra bad
  change 0 < (j.cell (j.h x t)).2.repair.healing.val at g
  simp [Control.D.repair,bad] at g

/-- The activated member cannot turn into a nonmember
on an interval on which positive Healing persists. -/
theorem loaded_member (first : member j.A x a) (at' : a ≤ t)
    (test : ∀ w ∈ Set.Icc a t, guard j.M j.h x w true)
    (high : ∀ w ∈ Set.Icc a t, 0 < (j.fields.repair (j.h x w)).healing.val) :
    member j.A x t := by
  by_contra lost
  obtain ⟨w,aw,wt,sw,dead,old⟩ := firstExit (x:=x) (P:=fun z => (j.A.F z).kind = .member)
    j.ground.regular.right j.ground.regular.finite at' first lost
  obtain ⟨u,act,mem⟩ := outgoing (x:=x) aw (test w ⟨aw.le,wt⟩) sw
    (fun _ h => old _ h.1 h.2)
  have live := loaded_live (j:=j) (x:=x) (t:=w) (high _ ⟨aw.le,wt⟩)
  have m : (j.readControl x u).center.2.kind = .member := mem
  have h : (j.readControl x u).center.2.kind.live := by rw [m];trivial
  rcases (j.physical (atTime j.h u) x _ act.called).switch h live with one|end'
  · exact dead (one.1.symm.trans m)
  exact dead ((finish_survives end' live).2.2.2.2.elim id (fun q => q.symm.trans m))
end Stage

end
end Gacs.Paper.Frontier
