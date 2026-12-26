module

public import Gacs.Paper.Gap15.Debt

/-! G → 15.12. Charge all unmarked retries to the original physical parent instead of paying a fresh arm for each retry. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {n : ℕ}
    {p : Fields A} {i j : ℕ}

namespace Boundary
variable (b : Boundary p n)

def atSite (i : ℕ) (v : Tip s) :=
  v.x = b.x i ∧ v.debt = b.debt i ∧
    corresponds p v.read (b.site i) (b.start i)

/-- The actual leading letter of any visit can represent it.
Neighbor fields are sampled afresh when continuing from this point. -/
theorem exists_tip (h : i ≤ n) : ∃ v, b.atSite i v := by
  let z := p.read (Fields.nearby (A := A) (b.site i) (b.start i))
  exact ⟨⟨b.x i,z,b.debt i,b.witnessed h⟩,rfl,rfl,rfl,rfl,rfl⟩

/-- Compute the base solely from the previous maximum. -/
theorem base_exact {v : Tip s} (e : b.atSite j v) (u : b.visit j i) :
    base v = b.peak i := by
  rw [base,e.1,e.2.1,b.value,b.same u]

/-- The time held across an arbitrary number of discarded
visits is exactly one physical service history at the earlier
parent. Its last read matches the donor for the next motion. -/
theorem charge (h : i ≤ n) (l : b.visit j i) (u : j = i ∨ b.markedAt i = false) :
    ∃ v, b.atSite j v ∧ ∃ y : Stay A v (b.time j) (b.time (i+1)),
      y.site = b.origin + v.x*s.B ∧
      corresponds p (y.reads y.ticks) (b.site i) (b.stop i) := by
  obtain ⟨z⟩ := b.span h l
  obtain ⟨a,g⟩ := b.parent j i h l
  obtain ⟨w,k,_⟩ := b.samples i h
  have zz := z.join a w k (u.imp_left (congrArg b.start)) (b.surface i h)
  have t : b.time j ≤ b.time (i+1) := by
    have r : ∀ m ≤ i, j ≤ m → b.time j ≤ b.time m := by
      intro m
      induction m with
      | zero => exact fun _ e => by rw [Nat.eq_zero_of_le_zero e]
      | succ m ih =>
        intro v o
        rcases o.eq_or_lt with y|y
        · rw [y]
        exact (ih (by omega) (by omega)).trans (b.ordered m (by omega))
    exact (r i le_rfl l.1).trans (b.ordered i h)
  have f : corresponds p (z.read 0) (b.site j) (b.start j) := by
    rw [b.site_eq l]
    have z₀ := z.state 0
    rwa [z.first] at z₀
  have q : b.debt j ≤ (z.read 0).u.center.healing.val := by
    rw [f.1]; exact b.witnessed (l.1.trans h)
  let v : Tip s := ⟨b.x j,z.read 0,b.debt j,q⟩
  have cell (k : ℕ) (e : k < z.n) : (z.read k).u.center.kind = .member := by
    rw [(z.state k).1]
    exact b.serviceKind j i h l _ ⟨(z.member k e.le).1,
      (z.consecutive k e).1.trans_le (z.member _ e).2⟩
  let y := z.collapse g zz cell (b.left j (l.1.trans h)) (b.right i h) t (b.x j) (b.debt j) q
  have d := z.state z.n
  rw [z.last] at d
  exact ⟨v,⟨rfl,rfl,f⟩,y,(b.site_eq l).symm,d⟩

end Boundary

end
end Gacs.Paper.Gap15
