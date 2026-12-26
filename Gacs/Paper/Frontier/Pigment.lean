module

public import Gacs.Paper.Frontier.Race

/-! G → E. §15.16 activation and §10.16 birthplace on the concrete color projection in §21.4. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

open Fifteen
namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d)

abbrev hue (k : j.L.S) := (j.cell k).2.core.val.color

theorem sameHue {x y : ℤ} {t u : Time}
    (h : j.hue (j.h y u) = j.hue (j.h x t)) : j.pigment y u = j.pigment x t := by
  funext i
  have z : i = 0 := Subsingleton.elim _ _
  rw [z]
  exact (p.color j.n _).trans (h.trans (p.color j.n _).symm)

/-- An ingress traced by the §15.16 analysis carries
the displayed color, and its donor really is present. -/
theorem donor (q : Gap15.funded j.s) {x : ℤ} {t u : Time} {l : Bool}
    (g : Gap15.Ingress j.A x u t l) :
    let y := Gap15.near j.A x l
    j.present y u ∧ j.pigment y u = j.pigment x t := by
  have c := g.copy (j.table q) rfl
  refine ⟨(j.ground.letters _ c.1).1,j.sameHue ?_⟩
  let a := Gap15.seen j.A x u
  let b := atCell j.A ⟨x,t⟩
  have e : ∃ call, Fourteen.explains a b call l := by
    rcases g.2.1 with ⟨_,e⟩|⟨_,e⟩ <;> exact ⟨_,e⟩
  obtain ⟨k,h⟩ := e
  obtain ⟨_,_,m,_,_,z,_⟩ := Fourteen.explained a b k l h
  have w : a.side l = j.A.F (j.h (Gap15.near j.A x l) u) :=
    (Fourteen.location j.A.M.L j.A.F z).2.2
  rw [w] at m
  exact m.symm

/-- Domain of a single §21.4 backward step, on the actual
projected site and with the full interval of control. -/
structure Walk where
  x : ℤ
  a : Time
  v : Time
  r : Time
  start : a ≤ r
  order : r ≤ v
  short : v ≤ r+readSlice p.base.plan j.n
  past : j.n = 0 ∨ j.M.P.upper ≤ a
  clear : safe j.w j.n x a v (9*B p.base.plan.R j.n)
  nearby : ∀ t, a ≤ t → t ≤ v → control (shown p.orbit) j.w j.n x t
  endHere : j.present x v

variable {j} (w : Walk j)

/-- At a controlled site no birth during the step can
use §10.16d's isolated-emergence alternative. The pre-birth
sample, not the newborn, witnesses the overlap. -/
theorem Walk.notIsolated {t : Time} (a : w.r < t) (b : t ≤ w.v) :
    ¬Ten.isolatedBefore j.M.L j.M.B j.h w.x t := by
  rintro ⟨r,l,g⟩
  obtain ⟨s,f,k⟩ := exists_between (max_lt a l)
  obtain ⟨y,d,h,e⟩ := (w.nearby s (w.start.trans (le_max_left _ _ |>.trans f.le))
    (k.le.trans b)).1
  have j₀ := (le_max_right _ _).trans_lt f
  have c := g s j₀ k y (j.display.mp e).1
  have len : 0 < j.M.B := (scales_pos p.base.plan.large j.n).1
  have z : |y-w.x| < 3*(j.M.B:ℤ) := h
  rw [abs_lt] at z
  have u : max y (w.x-2*(j.M.B:ℤ)) ∈ Set.Ico (w.x-2*(j.M.B:ℤ)) (w.x+3*(j.M.B:ℤ)) :=
    ⟨by omega,by omega⟩
  exact Set.disjoint_left.mp c u ⟨by omega,by omega⟩

end Stage

end
end Gacs.Paper.Frontier
