module

public import Gacs.Paper.Frontier.CradleFirst

/-! The recipient of a grant inherits the actual donor hue throughout the live remainder, regardless of elapsed time. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {s : Level} {S D : Type} {A : Scene s S D}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ} {j : Bool}
open SelfOrg Control FirstHue
open scoped Control
variable {p : Design} {δ : ℝ} {r : Stage p δ} {k : ℕ}
open Nineteen

theorem recipient (stable : Fixed A) (c : Locus.Column A x a b)
    (g : Taken A x a b o u v j) :
    (atCell A ⟨Gap15.near A x j,u⟩).color = (atCell A ⟨x,b⟩).color := by
  refine (grantHue g.grant).trans ?_
  obtain ⟨t,_,w,endAt,_,sites,call⟩ := (g.interval c).history
  have live (i : ℕ) (ok : i ≤ w.n) : (A.F (A.h x (w.t i))).kind.live := by
    have e : (A.F (A.h x (w.t i))).kind = .member := (g.kept _ (sites i ok)).2
    rw [e];trivial
  have h (i : ℕ) (ok : i ≤ w.n) :
      (A.F (A.h x v)).color = (A.F (A.h x (w.t i))).color := by
    induction i with
    | zero => rw [w.first]
    | succ i ih =>
      exact (ih (by omega)).trans (stable _ _ ⟨call i ok,live i (by omega),live _ ok⟩)
  have done := h w.n le_rfl
  rw [w.last,endAt] at done
  exact done

end
end Gacs.Paper.Frontier.Cradle.Splice

