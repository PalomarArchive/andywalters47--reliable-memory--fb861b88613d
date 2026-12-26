module

public import Gacs.Paper.S17.BeamRead

/-! §16.4 → §20.2. Follow a pair of directed rays through the central clock and keep the period cut outside their active segment. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

open Fifteen Gap15

/-- Prove a row property up to an arbitrary real date by using
the physical integer jumps. At an interior jump all prior rows
from the given start are available, including a clipped first row. -/
theorem row_induction {S : Type} {g : History ℤ S} (dg : discrete g)
    (P : Config ℤ S → Prop)
    (advance : ∀ t ∈ Set.Icc a b, (∀ w ∈ Set.Ico a t, P (atTime g w)) → P (atTime g t))
    {t : Time} (k : t ∈ Set.Icc a b) : P (atTime g t) := by
  let y : Time := max a ⌊t⌋₊
  have yt : y ≤ t := max_le k.1 (Nat.floor_le zero_le)
  have hold : atTime g y = atTime g t := by
    have e : ⌊y⌋₊ = ⌊t⌋₊ := le_antisymm (Nat.floor_mono yt)
      ((Nat.le_floor_iff zero_le).mpr (le_max_right _ _))
    funext x
    exact (dg _ y).trans ((congrArg (fun n : ℕ => g x ↑n) e).trans (dg _ t).symm)
  rw [←hold]
  apply advance y ⟨le_max_left _ _,yt.trans k.2⟩
  intro w l
  exact row_induction dg P advance (t:=w) ⟨l.1,l.2.le.trans (yt.trans k.2)⟩
termination_by ⌊t⌋₊
decreasing_by
  exact Nat.floor_lt zero_le |>.mpr ((lt_max_iff.mp l.2).resolve_left l.1.not_gt)

namespace Stage.Closed

variable {p : Design} {d : ℝ} {j : Stage p d} (e : j.Closed)
variable {side dir : Bool} {i : ℕ}

/-- The working interval for a lower-bound trace. All rays use the
same center. Only membership and siblinghood are recorded here. -/
structure Beam (side : Bool) (t : Time) : Prop where
  cells : ∀ dir i, i ≤ Twelve.reach → member j.A (e.ray side dir i) t
  bonds : ∀ dir i, i < Twelve.reach → neighborsAt j.A (e.ray side dir i) dir t

/-- Side switch on a back step of the ray. -/
theorem ray_back (side dir : Bool) (i : ℕ) :
    near j.A (e.ray side dir (i+1)) (!dir) = e.ray side dir i := by
  rw [←e.ray_next]
  exact back_site ..

/-- A living clock segment supplies genuine members next
to every inner site, with actual contact in both directions. -/
theorem both (g : e.Beam side t) (l : i < Twelve.reach) (r : Bool) :
    member j.A (near j.A (e.ray side dir i) r) t ∧
    neighborsAt j.A (e.ray side dir i) r t := by
  by_cases h : r = dir
  · subst r
    exact ⟨by rw [e.ray_next]; exact g.cells _ _ l, g.bonds _ _ l⟩
  have n : r = !dir := by cases r <;> cases dir <;> simp_all
  subst r
  cases i with
  | zero =>
    rw [e.ray_zero side dir,←e.ray_zero side (!dir)]
    exact ⟨by rw [e.ray_next]; exact g.cells _ _ l,g.bonds _ _ l⟩
  | succ i =>
    unfold Gap15.neighborsAt
    rw [e.ray_back]
    have prior := g.bonds dir i (by omega)
    unfold Gap15.neighborsAt at prior
    rw [e.ray_next] at prior
    exact ⟨g.cells _ _ (by omega),Thirteen.swap _ _ _ prior⟩

/-- Moving from the protected center towards a flank consumes
at most one unit of headroom per pitch in either direction. -/
theorem before_cut (g : e.Beam side t) (l : i ≤ Twelve.reach)
    (room : Twelve.reach < e.reading side t) (yet : e.reading side t + j.s.Q < j.s.U) :
    (j.A.F (j.h (e.ray side dir i) t)).age.val < j.s.U-1 := by
  have margin (k : ℕ) (lk : k ≤ Twelve.reach) :
      let age := (j.A.F (j.h (e.ray side dir k) t)).age.val
      e.reading side t ≤ age+k ∧ age ≤ e.reading side t+k := by
    induction k with
    | zero => simp [ray_zero,reading]
    | succ k ih =>
      have w := link_facts _ _ _ (g.bonds dir k lk)
      rw [e.ray_next] at w
      have u := w.1
      change consistentTime (j.A.F (j.h (e.ray side dir k) t)).toCell
        (j.A.F (j.h (e.ray side dir (k+1)) t)).toCell at u
      have b := ih (by omega)
      have h := (stages j.s).1
      unfold consistentTime common Thirteen.layer straddle cutPair at u
      unfold Twelve.reach delta at lk room
      change e.reading side t + j.s.Q < (atLevel p.base j.n).U at yet
      dsimp only at b ⊢
      omega
  have := (stages j.s).1
  have w := (margin i l).2
  unfold Twelve.reach delta at l
  omega
end Stage.Closed

end
end Gacs.Paper.Frontier
