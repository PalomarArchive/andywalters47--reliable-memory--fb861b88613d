module

public import Gacs.Paper.S15.Half

/-! Lemma 15.8(a). Count actual colony
starts, rather than bounding only the
diameter of the set of sites. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {p q i : Event} {ps : List Event}

def oneBase (p : Event) (ps : List Event) :=
  ∀ i, vertex p ps i → baseAt A p = baseAt A i

def three (p : Event) (ps : List Event) :=
  ∃ z : ℤ, ∀ i, vertex p ps i →
    colonyAt A i = z ∨ colonyAt A i = z + s.Q*(s.B : ℤ) ∨
      colonyAt A i = z + 2*s.Q*(s.B : ℤ)

/-- The entire set of raw addresses
belongs to one of the two aligned
intervals of width 3Q including the
central colony, even for germ growth. -/
theorem three_blocks (h : Chain (withinStep A) p ps q) (m : missed A p ps ≤ delta+1) :
    ∃ k : ℤ, (k = -2 ∨ k = 0) ∧ ∀ i, vertex p ps i →
      k*s.Q ≤ addrAt A i ∧ addrAt A i < (k+3)*s.Q := by
  have q₀ := (stages s).1
  have lim (i) : -(2*(s.Q:ℤ)) ≤ addrAt A i ∧ addrAt A i < 3*s.Q :=
    (atCell A i).addr.property
  rcases center_band A h m with r|l
  · refine ⟨0,Or.inr rfl,fun i v => ?_⟩
    have t := r i v
    simp only [center,delta] at t
    have b := lim i
    omega
  refine ⟨-2,Or.inl rfl,fun i v => ?_⟩
  have t := l i v
  simp only [center,delta] at t
  have b := lim i
  omega

/-- A raw address in the kth block
determines precisely the kth colony
start, also for negative k. -/
theorem block (i : Event) {k : ℤ} (a : k*s.Q ≤ addrAt A i)
    (b : addrAt A i < k*s.Q + s.Q) :
    colonyAt A i = baseAt A i + k*s.Q*(s.B:ℤ) := by
  have e : addrAt A i % (s.Q:ℤ) = addrAt A i - k*s.Q := by
    rw [← Int.sub_mul_emod_self_right _ k,Int.emod_eq_of_lt (by omega) (by omega)]
  change i.x - addrAt A i % (s.Q:ℤ) * s.B =
    i.x - addrAt A i * s.B + k*s.Q*s.B
  rw [e]
  ring

/-- In one common coordinate system,
the segment meets at most three successive
colonies in the exact sense of D12.3. -/
theorem three_starts (h : Chain (withinStep A) p ps q)
    (m : missed A p ps ≤ delta+1) (o : oneBase A p ps) : three A p ps := by
  obtain ⟨k,_,v⟩ := three_blocks A h m
  refine ⟨baseAt A p + k*s.Q*(s.B:ℤ),fun i t => ?_⟩
  rw [o i t]
  obtain ⟨a,b⟩ := v i t
  rw [add_mul] at b
  by_cases l : addrAt A i < k*s.Q + s.Q
  · exact Or.inl (block A i a l)
  by_cases u : addrAt A i < (k+1)*s.Q + s.Q
  · right; left
    rw [block A i (k := k+1) (by rw [add_mul]; omega) u]
    ring
  rw [add_mul] at u
  right; right
  rw [block A i (k := k+2) (by rw [add_mul]; omega) (by rw [add_mul]; omega)]
  ring

/-- At bottom level the common coordinate
system follows from the links themselves. -/
theorem grid_three (g : Grid A) (b : A.M.B = s.B)
    (h : Chain (withinStep A) p ps q) (m : missed A p ps ≤ delta+1) :
    three A p ps := three_starts A h m (fun _ v => base_chain A g b h v)

end
end Gacs.Paper.Fifteen
