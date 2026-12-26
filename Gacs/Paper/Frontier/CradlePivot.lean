module

public import Gacs.Paper.Frontier.CradlePassageGoal

/-! Locate a last run of same-colour nonmembers after all writers reach the late period. The grid is that of the real orbit. -/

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

theorem onGrid (r : Stage p δ) (h : Mark r o u d m)
    (l : (⌊u⌋₊:Time) ≤ v) (k : v ≤ u) : Mark r o v d m := by
  intro i site
  let y := pitch r o i
  have eql : ⌊v⌋₊ = ⌊u⌋₊ :=
    le_antisymm (Nat.floor_mono k) (Nat.le_floor l)
  have eq : r.h y v = r.h y u :=
    (r.gridline y v).trans ((congrArg (fun n : ℕ => r.h y n) eql).trans (r.gridline y u).symm)
  have pos : atCell r.A ⟨y,v⟩ = atCell r.A ⟨y,u⟩ :=
    congrArg (fun c => (r.cell c).2.core.val) eq
  dsimp only
  unfold y at pos
  rw [pos]
  exact h i site

theorem pivot : PivotGoal := by
  intro p δ r o a u d late voted
  have mark : Mark r o u d (12000*r.s.Q) := by
    intro i site
    obtain ⟨⟨bank,hue⟩,age⟩ := voted i site
    obtain ⟨m,base,_⟩ := bank u late le_rfl
    refine ⟨⟨m.live,m.former,?_⟩,base,hue u late le_rfl⟩
    change r.s.U-1 ≤ posAge r (pitch r o i) u + 12000*r.s.Q
    unfold Rain.base at age
    omega
  have h : ∃ k, Ramp r o u d k :=
    ⟨⌊u⌋₊,Nat.floor_le zero_le,fun _ e => onGrid r mark e.1 e.2⟩
  exact ⟨Nat.find h,Nat.find_spec h,fun _ earlier => Nat.find_min h earlier⟩

end
end Gacs.Paper.Frontier.Cradle.Splice

