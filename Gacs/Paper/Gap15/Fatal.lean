module

public import Gacs.Paper.Gap15.Trace

/-! G → 15.16. Take the last actual death at each aligned site and order these death dates. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {n i j : ℕ}
    {p : Fields A} {x y : ℤ}

namespace Boundary
variable (b : Boundary p n)

/-- Definition 15.15 case 1, together with the actual nonliving
output. General death jumps in 15.12 are not silently counted as
deaths of every intervening site. -/
def singleDeaths :=
  ∀ i < n, b.x i < b.x (i+1) → b.x (i+1) = b.x i+1 ∧
    switch A.h (b.site i) (b.time (i+1)) ∧
    ¬(atCell A ⟨b.site i,b.time (i+1)⟩).kind.live

/-- The successive boundary dates are nondecreasing, including
any final interval with no further change. -/
theorem time_mono (h : j ≤ n+1) (u : i ≤ j) : b.time i ≤ b.time j := by
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero u]
  | succ j ih =>
    rcases u.eq_or_lt with c|c
    · rw [c]
    exact (ih (by omega) (by omega)).trans (b.ordered j (by omega))

def below (x : ℤ) := (Finset.range (n+1)).filter fun k => b.site k ≤ x
def finalIndex (x : ℤ) :=
  if h : (b.below x).Nonempty then (b.below x).max' h else 0
def crossedAt (x : ℤ) := b.time (b.finalIndex x+1)

/-- The last boundary index on or outside a site is well defined
for every site between the two endpoints. -/
theorem finalVisit (l : b.site 0 ≤ x) (r : x < b.site n) :
    b.finalIndex x < n ∧ b.site (b.finalIndex x) ≤ x ∧
    ∀ i ≤ n, b.site i ≤ x → i ≤ b.finalIndex x := by
  have e : (b.below x).Nonempty :=
    ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),l⟩⟩
  have q : b.finalIndex x ∈ b.below x := by
    rw [finalIndex,dite_eq_left e]
    exact Finset.max'_mem _ _
  obtain ⟨u,v⟩ := Finset.mem_filter.mp q
  have s₀ := Finset.mem_range.mp u
  refine ⟨lt_of_le_of_ne (by omega) (fun t => ?_),v,?_⟩
  · rw [t] at v
    exact r.not_ge v
  intro i h w
  rw [finalIndex,dite_eq_left e]
  exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),w⟩)

/-- Dates of last passage respect spatial order, regardless
of the number and direction of earlier crossings. -/
theorem ordered_death (l : b.site 0 ≤ x) (r : y < b.site n) (v : x ≤ y) :
    b.crossedAt x ≤ b.crossedAt y := by
  have w := b.finalVisit l (v.trans_lt r)
  have k := b.finalVisit (l.trans v) r
  exact b.time_mono (Nat.succ_le_succ k.1.le)
    (Nat.succ_le_succ (k.2.2 _ w.1.le (w.2.1.trans v)))

/-- Each aligned site in the swept strip really was killed
at its last crossing. A width estimate alone would not imply it. -/
theorem death (d : b.singleDeaths) (l : b.site 0 ≤ x) (r : x < b.site n)
    (align : (s.B:ℤ) ∣ b.site n-x) :
    b.site (b.finalIndex x) = x ∧
    b.time 0 ≤ b.crossedAt x ∧ b.crossedAt x ≤ b.time n ∧
    switch A.h x (b.crossedAt x) ∧ ¬(atCell A ⟨x,b.crossedAt x⟩).kind.live := by
  obtain ⟨u,e,g⟩ := b.finalVisit l r
  let i := b.finalIndex x
  have v : x < b.site (i+1) :=
    lt_of_not_ge fun h => Nat.not_succ_le_self _ (g _ u h)
  have a : b.x i < b.x (i+1) := by
    by_contra! f
    have t : b.site (i+1) ≤ b.site i :=
      add_le_add_right (mul_le_mul_of_nonneg_right f (by positivity)) _
    exact v.not_ge (t.trans e)
  obtain ⟨k,s₀,h⟩ := d i u a
  have jump : b.site (i+1) = b.site i+s.B := by
    rw [site,site,k]; ring
  have m : (s.B:ℤ) ∣ b.site n-b.site i := by
    refine ⟨b.x n-b.x i,?_⟩
    unfold site; ring
  have w : (s.B:ℤ) ∣ x-b.site i := by
    simpa only [sub_sub_sub_cancel_left] using dvd_sub m align
  change b.site i ≤ x at e
  have c : b.site i = x := by
    rw [jump] at v
    by_contra f
    have j₀ := Int.le_of_dvd (sub_pos.mpr (lt_of_le_of_ne e f)) w
    omega
  rw [c] at s₀ h
  exact ⟨c,b.time_mono (Nat.le_succ_of_le u) (Nat.zero_le _),
    b.time_mono (Nat.le_succ _) u,s₀,h⟩

end Boundary

end
end Gacs.Paper.Gap15
