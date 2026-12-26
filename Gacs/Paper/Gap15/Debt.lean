module

public import Gacs.Paper.Gap15.Boundary

/-! G → 15.12. Derive the arm debt and the existence of a real marking observation on charged returns. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {n : ℕ}
    {p : Fields A} {i j : ℕ}

theorem Route.here (r : Route n) (i : ℕ) : r.visit i i :=
  ⟨le_rfl,rfl,fun k a b => by rw [le_antisymm b a]⟩

namespace Boundary
variable (b : Boundary p n)

/-- The mask of unmarked departures is read from the old donor,
including when that site has already made other attempts. -/
theorem offered (h : i < n) (e : b.x (i+1) = b.x i-1) :
    b.markedAt i = false := by
  have k := (b.birth h e).2
  obtain ⟨z⟩ := b.span h.le (b.here i)
  have u : ∀ m ≤ z.n, (z.read 0).u.center.decaying = true →
      (z.read m).u.center.decaying = true := by
    intro m
    induction m with
    | zero => exact fun _ l => l
    | succ m ih => exact fun v l =>
        (carried (z.next m v) (z.live m v)).2 (Or.inl (ih (by omega) l))
  have v := u z.n le_rfl
  rw [(z.state 0).1,z.first,(z.state z.n).1,z.last] at v
  exact Bool.eq_false_iff.mpr fun f => Bool.false_ne_true (k.symm.trans (v f))

/-- Each site's first carrier has at least the number of steps
currently owed. Recovery of the debt on return uses its recorded
control, never a matching assumption about the incoming numbers. -/
theorem witnessed (h : i ≤ n) :
    b.debt i ≤ (b.first i).healing.val := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero =>
      have l : b.peak 0 ≤ b.x 0 := b.under _ fun j k => by rw [Nat.eq_zero_of_le_zero k]
      unfold Route.debt
      omega
    | succ i =>
      change i+1 ≤ n at h
      rcases b.jump i h with g|g
      · rw [b.push g,(b.birth h g).1,b.preserve (by omega : i ≤ n) (b.here i)]
        exact Nat.succ_le_succ (ih i (by omega) (by omega))
      by_cases u : b.x (i+1) ≤ b.peak i
      · obtain ⟨j,m,e,_⟩ := b.revisit h g u
        have f := (b.preserve h (b.here (i+1))).symm.trans (b.preserve h e)
        rw [f,← b.balance e]
        exact ih j (by omega) (by omega)
      have l : b.peak (i+1) ≤ b.x (i+1) := by
        refine b.under _ fun j v => ?_
        rcases v.eq_or_lt with w|w
        · rw [w]
        exact (b.before (by omega : j ≤ i)).trans (le_of_not_ge u)
      unfold Route.debt
      omega

/-- A charged return to a site inside the previous peak has
a witness for the actual marking call while its child was out. -/
theorem return_log {w : FrontRead s}
    (h : i < n) (u : b.x i < b.x (i+1)) (v : b.x (i+1) ≤ b.peak i)
    (keep : b.keep b.markedAt (i+1))
    (f : corresponds p w (b.site (i+1)) (b.start (i+1))) :
    ∃ r, Nonempty (Behind r w) := by
  obtain ⟨j,m,e,a⟩ := b.revisit h u v
  have start := b.offered (m.trans h) a
  have mark := keep.resolve_right (fun g => by have := g j e; omega)
  obtain ⟨d,g⟩ := b.parent j (i+1) h e
  have x := b.samples (i+1) h
  have q := (b.samples j (m.trans h).le).2.1
  change switch A.h (b.site j) _ at q
  rw [b.site_eq e] at q
  have t : p.Watch (b.site (i+1)) (b.start j) (b.start (i+1)) := by
    have k := Set.Icc_subset_Icc (le_refl (b.start j)) x.1
    exact ⟨g.regular,g.finite,g.high,g.test,g.law,g.saved,fun t l => g.bright _ (k l),
      fun t l => g.guard _ (k l),fun t l => g.support t ⟨l.1,l.2.trans_le x.1⟩⟩
  obtain ⟨z⟩ := t.sample d q x.2.1
  refine ⟨_,z.notice f ?_ ?_⟩
  · rw [(z.state 0).1,z.first,← b.site_eq e]
    exact start
  rw [f.1]
  exact mark

end Boundary

end
end Gacs.Paper.Gap15
