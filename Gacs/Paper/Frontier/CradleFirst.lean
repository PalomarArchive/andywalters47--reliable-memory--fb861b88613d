module

public import Gacs.Paper.Frontier.CradleFamilyGoal

/-! The first time this physical colour occurs at this base is attained, even on the upper, staggered histories. -/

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

variable {d : Bool}

theorem seenFloor (m : Owned r o x b d) : Owned r o x ⌊b⌋₊ d := by
  have eq : atCell r.A ⟨x,b⟩ = atCell r.A ⟨x,⌊b⌋₊⟩ :=
    congrArg (fun c => (r.cell c).2.core.val) (r.gridline x b)
  unfold Owned belonging Fifteen.baseAt at *
  rw [←eq]
  exact m

theorem first : FirstGoal := by
  intro p δ r o x b d cur
  let P (i : ℕ) := ∃ y, Owned r o y i d
  have h : ∃ i, P i := ⟨_,x,seenFloor cur⟩
  obtain ⟨y,atY⟩ := Nat.find_spec h
  have bound : Nat.find h ≤ ⌊b⌋₊ := Nat.find_min' h ⟨x,seenFloor cur⟩
  refine ⟨y,Nat.find h,(Nat.cast_le.mpr bound).trans (Nat.floor_le zero_le),atY,?_⟩
  intro z t old e
  exact Nat.find_min h ((Nat.floor_lt zero_le).mpr old) ⟨z,seenFloor e⟩

theorem spot (mem : belonging r.A o x b) : ∃ i < r.s.Q, x = pitch r o i := by
  have law : Twelve.legal (atCell r.A ⟨x,b⟩).toHead := (r.data x b).core.property
  exact writer (((Twelve.placed x _ law).1 mem.2).trans mem.1)

theorem grantHue (e : Ingress A x u v j) :
    (atCell A ⟨Gap15.near A x j,u⟩).color = (atCell A ⟨x,v⟩).color := by
  let w := Gap15.seen A x u
  let z := atCell A ⟨x,v⟩
  have g : ∃ c, explains w z c j := by
    rcases e.2.1 with ⟨_,h⟩|⟨_,h⟩ <;> exact ⟨_,h⟩
  obtain ⟨c,q⟩ := g
  obtain ⟨_,_,copy,_,_,adj,_⟩ := explained w z c j q
  have eq : w.side j = A.F (A.h (Gap15.near A x j) u) := (location A.M.L A.F adj).2.2
  rw [eq] at copy
  exact copy.symm

end
end Gacs.Paper.Frontier.Cradle.Splice

