module

public import Gacs.Paper.S17.ApertureCredit

/-! §17.2. Every receipt cluster in an initially empty strip has an actual grant path to the exterior. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

variable {r : Rims j.s}

/-- The direction points away from the supporting old piece.
All edges from that piece to k have received actual grants. -/
def chainAt (j : Stage p d) (x : ℤ) (r : Rims j.s) (a t : Time) (k : ℕ) (dir : Bool) :=
  ∀ l, (if dir then r.L ≤ l+1 ∧ l < k else k ≤ l ∧ l < r.R) →
    entryEdge j.A x a t l

/-- Bracket a missing chain by the nearest two unpaid edges.
The component between them would have had to fill without a
first grant. An entirely empty starting aperture is used only
on that component. -/
theorem chain_exists (f : funded j.s)
    (safe : j.watchedRow x a b) (stay : Retained j.A x a b)
    (age : ∀ z, r.L ≤ z → z < r.R → Seventeen.young j.A (Seventeen.baseAt j.A x z) a b)
    (empty : ∀ z, r.L ≤ z → z < r.R → ¬member j.A (Seventeen.baseAt j.A x z) a)
    (start : a ≤ t) (stop : t ≤ b)
    (live : member j.A (Seventeen.baseAt j.A x k) t) :
    ∃ dir, j.chainAt x r a t k dir := by
  by_contra! neither
  have left := neither true
  have right := neither false
  simp only [chainAt,ite_true,Bool.false_eq_true,ite_false] at left right
  push Not at left right
  let P := fun n => entryEdge j.A x a t n
  let L := (Finset.range k).filter (fun n => r.L ≤ n+1 ∧ ¬P n)
  let R := (Finset.range r.R).filter (fun n => k ≤ n ∧ ¬P n)
  obtain ⟨l,⟨l₀,lk⟩,out⟩ := left
  obtain ⟨h,⟨kh,h₀⟩,out'⟩ := right
  have ln : L.Nonempty := ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lk,l₀,out⟩⟩
  have rn : R.Nonempty := ⟨h,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h₀,kh,out'⟩⟩
  let m := L.max' ln
  let n := R.min' rn
  obtain ⟨ms,ml,mx⟩ := Finset.mem_filter.mp (L.max'_mem ln)
  obtain ⟨ns,kn,nx⟩ := Finset.mem_filter.mp (R.min'_mem rn)
  change m+1 ≥ r.L at ml
  change k ≤ n at kn
  have mk : m < k := Finset.mem_range.mp ms
  have nr : n < r.R := Finset.mem_range.mp ns
  have q := r.inside
  have pair (i) (u : m < i) (v : i < n) : j.heldPair x t i := by
    refine priorPair.paid (.inl ?_) f safe stay (by omega) stop
    by_contra bad
    rcases lt_or_ge i k with low|high
    · exact u.not_ge (L.le_max' i (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr low,by omega,bad⟩))
    exact v.not_ge (R.min'_le i (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),high,bad⟩))
  have full (i) (u : m+1 ≤ i) (v : i < n+1) :
      member j.A (Seventeen.baseAt j.A x i) t := by
    rcases lt_trichotomy i k with lt|eq|gt
    · exact (pair i u (by omega)).1
    · exact eq.symm ▸ live
    have h := (pair (i-1) (by omega) (by omega)).2.1
    rwa [Nat.sub_add_cancel (by omega)] at h
  rcases contact_boundary f safe stay age start stop ml nr (by omega)
      (fun i e g => empty i (ml.trans e) (by omega)) full with ⟨_,old⟩|⟨_,old⟩
  · exact mx old
  exact nx old
end Stage

end
end Gacs.Paper.Frontier
