module

public import Gacs.Paper.S17.PatchThaw

/-! §16.4 → §20.2. Convert a protected ordinary column into the physical lower dwell. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

/-- A single uninterrupted clock on a strip of width 43 supplies
the actual charges of the completed pair. The first approach to the
cut is enough, even if the guard extends through the following cut. -/
theorem patch_fast (z : inside j.s i Twelve.reach) (safe : j.cleanStrip x i Twelve.reach a b)
    (young : (stateRow j.r j.h x a i).age.val + 4223 ≤ j.s.Q)
    (bridge : ∀ t ∈ Set.Icc a b, (∀ u ∈ Set.Ico a t, j.belowAt x i u) →
      j.Strip x i Twelve.reach t ∧ (stateRow j.r j.h x t i).age.val < j.s.U-1)
    (late : ∃ t ∈ Set.Icc a b, ¬j.belowAt x i t) :
    Nonempty (Fast j.r j.h j.c j.M a b) := by
  let y := Nineteen.place j.s x i
  let P := fun u => (j.A.F u).age.val+j.s.Q < j.s.U
  have low : j.belowAt x i a := by unfold belowAt Level.U; omega
  obtain ⟨t,h,cut⟩ := late
  obtain ⟨w,aw,wt,last,seen,pre⟩ := firstExit (P:=P) (x:=y)
    j.ground.regular.right j.ground.regular.finite h.1 low cut
  have wb := wt.trans h.2
  have trace (u : Time) (l : u ∈ Set.Icc a w) :=
    bridge u ⟨l.1,l.2.trans wb⟩ (fun r q => pre r q.1 (q.2.trans_le l.2))
  have uc (u : Time) (l : u ∈ Set.Icc a w) :
      (j.A.F (j.h y u)).age.val < j.s.U-1 := (trace u l).2
  obtain ⟨r,cold⟩ := patch_ready z (safe.sub le_rfl le_rfl wb)
    aw.le (fun u q => (trace u q).1)
  have high : j.s.U ≤ (j.A.F (j.h y w)).age.val+j.s.Q := le_of_not_gt seen
  have elapsed : j.pinTime a Twelve.reach ≤ w := by
    by_contra! short
    have q : (j.A.F (j.h y w)).age.val ≤ j.s.Q := j.pin_upper r short.le uc young
    have := (stages j.s).1
    unfold Level.U at high
    omega
  have r' := r.during le_self_add elapsed le_rfl
  have q := j.pin_upper (r.during le_rfl le_self_add elapsed) le_rfl
    (fun u l => uc u ⟨l.1,l.2.trans elapsed⟩) young
  exact duration le_self_add wb r' cold last q high

end Stage

end
end Gacs.Paper.Frontier
