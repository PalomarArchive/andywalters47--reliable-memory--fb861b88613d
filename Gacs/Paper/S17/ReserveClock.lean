module

public import Gacs.Paper.S17.ReserveFloor

/-! §20.2. Stop the same vertical proof earlier to leave the buffer required by §17.2. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

def beforeEnd (j : Stage p d) (x : ℤ) (i : ℕ) (t : Time) :=
    (stateRow j.r j.h x t i).age.val + 6*j.s.Q < j.s.U

/-- The six-Q stopping point comes strictly before the old
one-Q stopping point in each work period. -/
theorem beforeEnd.below (q : j.beforeEnd x i t) : j.belowAt x i t := by
  unfold beforeEnd at q
  unfold belowAt
  omega

/-- Reaching the reserved cutoff on a protected pitch is enough
for the entire duration test, regardless of subsequent events. -/
theorem paid_threshold (z : inside j.s i Twelve.reach) (safe : j.cleanStrip x i Twelve.reach a b)
    (young : (stateRow j.r j.h x a i).age.val + 4223 ≤ j.s.Q)
    (bridge : ∀ t ∈ Set.Icc a b, (∀ u ∈ Set.Ico a t, j.beforeEnd x i u) →
      j.Strip x i Twelve.reach t ∧ (stateRow j.r j.h x t i).age.val < j.s.U-1)
    (late : ∃ t ∈ Set.Icc a b, ¬j.beforeEnd x i t) :
    a+j.s.next.low ≤ b := by
  let y := Nineteen.place j.s x i
  let P := fun u => (j.A.F u).age.val+6*j.s.Q < j.s.U
  have low : j.beforeEnd x i a := by unfold beforeEnd Level.U Level.stop; omega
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
  have high : j.s.U ≤ (j.A.F (j.h y w)).age.val+6*j.s.Q := le_of_not_gt seen
  have elapsed : j.pinTime a Twelve.reach ≤ w := by
    by_contra! short
    have q : (j.A.F (j.h y w)).age.val ≤ j.s.Q := j.pin_upper r short.le uc young
    have := (stages j.s).1
    unfold Level.U Level.stop at high
    omega
  have r' := r.during le_self_add elapsed le_rfl
  have q := j.pin_upper (r.during le_rfl le_self_add elapsed) le_rfl
    (fun u l => uc u ⟨l.1,l.2.trans elapsed⟩) young
  exact ((add_le_add_left le_self_add _).trans (duration_margin r' cold last q high)).trans wb


end Stage

end
end Gacs.Paper.Frontier
