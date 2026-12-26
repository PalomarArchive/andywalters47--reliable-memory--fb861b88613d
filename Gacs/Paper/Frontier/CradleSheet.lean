module

public import Gacs.Paper.Frontier.CradleSheetGoal

/-! §14.8. All addresses of the full label follow from a single late pitch. The selected addresses are inside the actual print interval. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {s : Level} {S D : Type} {A : Scene s S D}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ} {j : Bool}

open Nineteen
variable {p : Design} {δ : ℝ} {r : Stage p δ}

/-- A single inspected position supplies its own switches and both
one-step neighbors. No extra inspection beyond the paid test. -/
theorem Survey.site (cover : Survey r o a b) {l : ℤ} (inner : innerAddr r.s l) :
    Locus.Column r.A (o+l*r.s.B) a b ∧
    ∀ v ∈ Set.Icc a b, viewed r.A (o+l*r.s.B) v := by
  have g := cover l.toNat (by unfold innerAddr at inner;omega)
  rw [Nineteen.place,Int.toNat_of_nonneg inner.1] at g
  refine ⟨strip_scan (r:=r.r) (c:=r.c) (M:=r.M)
    rfl rfl rfl rfl r.ground g.dry g.old g.span _ (by simp),?_⟩
  exact fun _ d => r.see g (by simp) d.1 d.2

theorem fixed (r : Stage p δ) : Fixed r.A := by
  intro w z h
  obtain ⟨_,_,call⟩ := r.side h.1
  exact (call.live_hue h.2.1 h.2.2.1).symm

theorem sheet : SheetGoal := by
  intro p δ r o x a t u m funds cover base stock loss past wait k dest
  let f := Locus.residue r.A x t
  have here : innerAddr r.s f := (located x _).1
  obtain ⟨i,j,e⟩ := signed_reach f k
  have path : Locus.Approach r.A o x (Nineteen.place r.s o k) t j i := by
    refine ⟨base,?_,?_⟩
    · have init : x-f*r.s.B = o := base
      unfold Nineteen.place
      rw [← e,←init]
      ring
    change innerAddr r.s (f+(i:ℤ)*sign j)
    rw [e]
    unfold innerAddr
    omega
  have size : i ≤ r.s.Q := by
    unfold innerAddr at here
    cases j <;> simp [sign] at e <;> omega
  have inspected : Sight r.A (Nineteen.place r.s o k) j i a t := by
    intro n low
    have inside : innerAddr r.s ((k:ℤ)-(n:ℤ)*sign j) := by
      unfold innerAddr at here ⊢
      cases j <;> simp [sign] at e ⊢ <;> omega
    have z := cover.site inside
    rw [sub_mul,←add_sub_assoc] at z
    exact z
  have room : m+1203*i+15000000*r.s.Q ≤ lossJ r.s := by
    unfold lossJ budgetJ
    rw [show attribUnits = 846302829 by decide]
    omega
  have charge : oldLag r.s i ≤ oldLag r.s r.s.Q :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) zero_le
  exact bank (fixed r) (r.table funds) r.orders (realClock r) (actualPurge r) inspected
    (cover k dest).span path stock room past ((add_le_add_right charge _).trans wait) le_rfl

end
end Gacs.Paper.Frontier.Cradle.Splice

