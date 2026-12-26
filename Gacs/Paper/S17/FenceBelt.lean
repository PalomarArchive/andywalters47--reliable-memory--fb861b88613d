module

public import Gacs.Paper.S17.FenceWish
public import Gacs.Paper.S17.RimCells

/-! §17.2. Localize the charging argument. The only initial observations requested outside the opening are 45 warm upper dwells. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground)
open Gap15 (Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t b : Time}
    {r : Rims s} {f : Gap15.Fields A} {z : Issuer s A.M} {p : Portal s A.M}

open Fifteen (atCell)
open Gap15 (near viewed belonging loadAt)
variable {j : Bool} {n m K : ℕ} {o : ℤ} {u v c : Time} {I : Set ℤ}

/-- A corridor measured from some pitch in the opening. -/
def around (A : Scene s S D) (I : Set ℤ) (K : ℕ) (x : ℤ) :=
  ∃ y ∈ I, |x-y| ≤ (K:ℤ)*A.M.B

/-- Reserve one pitch for every possible earlier donor move.
A depth jump through the opening can start this budget afresh. -/
def chargedAt (f : Gap15.Fields A) (I : Set ℤ) (K : ℕ) (x : ℤ) (t : Time) :=
  ∃ y ∈ I, |x-y| + (loadAt f ⟨x,t⟩:ℤ)*A.M.B ≤ (K:ℤ)*A.M.B

/-- Omitting the stored load weakens the spatial test. -/
theorem chargedAt.inside (h : chargedAt f I K x t) : around A I K x := by
  obtain ⟨y,hy,p⟩ := h
  exact ⟨y,hy,(le_add_of_nonneg_right (by positivity)).trans p⟩

/-- A newly reached neighbor of the opening has sufficient
spatial allowance for every possible count including damaged
values. -/
theorem neighbor_charged (f : Gap15.Fields A) (bound : healSpan+1 ≤ K)
    (loc : x ∈ I) (j : Bool) (u : Time) : chargedAt f I K (near A x j) u := by
  have h : |near A x j-x| = (A.M.B:ℤ) := by cases j <;> simp [Gap15.near,Ten.shift]
  refine ⟨x,loc,?_⟩
  rw [h,add_comm,←add_one_mul]
  exact mul_le_mul_of_nonneg_right (by have := Locus.load_bound f ⟨near A x j,u⟩;omega)
    (by positivity)

/-- A step to an earlier donor decreases the stored load, so
the earlier seat stays in the same corridor with its reserve. -/
theorem chargedAt.payer (h : chargedAt f I K x t)
    (p : loadAt f ⟨x,t⟩ = loadAt f ⟨near A x j,u⟩ + 1) :
    chargedAt f I K (near A x j) u := by
  obtain ⟨y,l,r⟩ := h
  have step : |near A x j-x| = (A.M.B:ℤ) := by cases j <;> simp [Gap15.near,Ten.shift]
  have d := abs_sub_le (near A x j) x y
  rw [step] at d
  rw [p,Nat.cast_add,Nat.cast_one,add_one_mul] at r
  exact ⟨y,l,by omega⟩

/-- Inputs on the physical corridor. The initial test allows
empty or sleeping seats. Only wrong live seats are forbidden.
Later occupancy or permanence is not a premise. -/
structure Fence (f : Gap15.Fields A) (I : Set ℤ) (o : ℤ) (K : ℕ) (a c b : Time)
    extends Scan f I a b where
  clock : Gap15.ClearClock f Gap15.Boundary.clearDelay
  warm : a+A.M.P.upper < c
  room' : healSpan+1 ≤ K
  short' : b ≤ a+Locus.reachSpan s
  limit : b ≤ a+11000000000*s.high
  checked : ∀ x, around A I K x → Locus.Column A x a b
  scans : ∀ x, around A I K x → ∀ v ∈ Set.Icc a b, viewed A x v
  fresh : ∀ x, around A I K x → x ∉ I → ∀ t ∈ Set.Icc c (c+45*A.M.P.upper),
    t ≤ b → ¬stray A o x t

end
end Gacs.Paper.Seventeen
