module

public import Gacs.Paper.S17.ClockMembers

/-! 17.2 → complete writer histories. Identify the exact remaining contact and cut checks in terms of real held members, with no choice of artificial observation rows. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ}
namespace Stage
variable (j : Stage p d) {x : ℤ} {r : Bool} {n : ℕ} {a u b t : Time}

/-- Only a change installed after the opening date from an
observation before it needs a check of the earlier adjacent port. -/
def outstanding (x : ℤ) (r : Bool) (a b : Time) :=
  ∀ t ∈ Set.Ioc a b, ∀ u, PhysicalRead j.A x u t → u < a →
    (j.markAt x t).age ≠ (j.markAt x u).age →
    guard j.M j.A.h x u true ∧
      j.markAt (Gap15.near j.A x r) u = j.markAt (Gap15.near j.A x r) a

/-- On a change, either the physical observation itself is a
member read inside the window or its earlier read is paid at
the opening. Both use the same neighboring record as the grid. -/
theorem actual_read {y : ℤ} (pos : Gap15.near j.A x r = y)
    (left : MemberRun j.A x a b) (right : MemberRun j.A y a b)
    (prior : j.outstanding x r a b) (time : t ∈ Set.Ioc a b)
    (act : PhysicalRead j.A x u t)
    (change : (j.markAt x t).age ≠ (j.markAt x u).age) :
    guard j.M j.A.h x u true ∧ member j.A y u ∧
    j.markAt y (max a u) = j.markAt y u := by
  rcases lt_or_ge u a with e|e
  · obtain ⟨test,same⟩ := prior t time u act e change
    rw [pos] at same
    rw [max_eq_left e.le]
    refine ⟨test,?_,same.symm⟩
    change (j.markAt y u).kind = .member
    rw [same]
    exact right.live a ⟨le_rfl,right.first⟩
  have u₀ : u ∈ Set.Icc a b := ⟨e,act.before.le.trans time.2⟩
  exact ⟨left.tests _ u₀,right.live _ u₀,by rw [max_eq_right e]⟩

/-- Verify the two non-age observations at the crossing,
without assuming a separate signed lag certificate. -/
theorem cut_at {y : ℤ} {i k : ℕ} (g : PairGrid j.A.h x y a b)
    (left : MemberRun j.A x a b) (right : MemberRun j.A y a b)
    (bit : j.retainedBit x a b) (bound : k < g.n) (ik : i ≤ k)
    (act : PhysicalRead j.A x u (g.date (k+1)))
    (old : j.A.h x (g.date i) = j.A.h x u)
    :
    resetReady (fun d => j.markAt x (g.date d))
      (fun d => j.markAt y (g.date d)) r i k := by
  intro last next free
  have this₀ : j.markAt x (g.date i) = j.markAt x u := by unfold markAt; rw [old]
  dsimp only at last next free ⊢
  rw [this₀] at last free
  have t := g.point (i:=k+1) bound
  have h : g.date (k+1) ∈ Set.Ioc a b :=
    ⟨(g.point bound.le).1.trans_lt (g.strict _ _ (Nat.lt_succ_self _) bound),t.2.1⟩
  have m : member j.A x u := by
    unfold member
    rw [←old]
    have v := g.point (ik.trans bound.le)
    exact left.live _ ⟨v.1,v.2.1⟩
  rw [this₀]
  have v := g.point (ik.trans bound.le)
  exact ⟨j.stable_bit bit h act m (left.live _ ⟨t.1,t.2.1⟩),
    right.live _ ⟨v.1,v.2.1⟩⟩

end Stage
end
end Gacs.Paper.Frontier
