module

public import Gacs.Paper.Frontier.CradleCapture

/-! A physical read exists on a clean nonvacant segment, including latency. -/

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

open Uniform.Live
variable {d : Bool}

theorem storedCapture (r : Stage p δ) (x : ℤ)
    (active : ∀ v ∈ Set.Icc a t, (atCell r.A ⟨x,v⟩).kind ≠ .vac)
    (clean : viewed r.A x t) (later : a < t) (fired : switch r.h x t) :
    ∃ u, PhysicalRead r.A x u t := by
  let g := r.ground
  obtain ⟨w,y,f,_⟩ := prior g.regular.finite (zero_le.trans_lt later) fired
  have m := max_lt later f.1
  have old : r.A.M.L.present (r.A.h x (max a w)) :=
    (p.present _ _).mpr (active _ ⟨le_max_left a w,m.le⟩)
  rw [throughout g.regular.right f (le_max_right _ _) m] at old
  have check := (clean t le_rfl
    (lt_add_of_pos_right _ (r.M.P.pos.trans_le r.M.P.ordered))).2
  obtain ⟨u,wu,k,h,eq,call⟩ := observation g.tests g.regular.right g.regular.finite
    y f old check
  have t₀ := (lt_add_of_pos_right u (div_pos r.M.P.pos (by norm_num) :
    0 < r.M.P.lower/4)).trans_le k
  refine ⟨u,t₀,h,call,fun _ d z => (throughout g.regular.right f
    (wu.le.trans d) z).trans eq.symm,?_⟩
  exact fun j p z q => z.not_ge (f.2.2 j (wu.trans p) q)

end
end Gacs.Paper.Frontier.Cradle.Splice


