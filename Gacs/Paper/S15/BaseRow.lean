module

public import Gacs.Paper.S15.Distance

/-! Pp.152–154, from the left edge
y₀ to the start x₀ of P₁. A domain
allows straddling links. First handle the
part within a work period separately. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {p q i : Event} {ps : List Event}
    {y : Event} {n : ℕ}

def across (y : Event) (i : ℕ) :=
  atCell A ⟨y.x + i*(s.B:ℤ),y.t⟩

def rowTo (y p : Event) (n : ℕ) :=
  p.x = y.x + n*(s.B:ℤ) ∧ p.t = y.t ∧ domain true (across A y) (n+1)

def rawTo (y p : Event) (n : ℕ) :=
  rowTo A y p n ∧ ∀ j, j < n → common (across A y j) (across A y (j+1))

/-- An uncut horizontal part H connects
points with exactly the same raw origin.
The address displacement is its link count. -/
theorem along_H (a : rawTo A y p n) :
    baseAt A y = baseAt A p ∧ addrAt A p = addrAt A y + n := by
  have d : onePeriod true (across A y) (n+1) :=
    ⟨a.1.2.2,fun j h => a.2 j (by omega)⟩
  have l := Twelve.offset (raw_run d) (Nat.lt_succ_self n)
  have r : addrAt A p = addrAt A y + n := by
    have t : (⟨y.x + n*(s.B:ℤ),y.t⟩ : Event) = p := by
      have x := a.1.1
      have u := a.1.2.1
      cases p; simp_all only
    simpa only [across,t,Nat.cast_zero,zero_mul,add_zero,addrAt] using l
  refine ⟨?_,r⟩
  change y.x - addrAt A y*s.B = p.x - addrAt A p*s.B
  rw [r,a.1.1]
  ring

/-- When both ends are ordinary, H
alone uses fewer than 3Q links. -/
theorem length_H (a : rawTo A y p n) (u : ordinary A y) (v : ordinary A p) :
    n < 3*s.Q := by
  have e := (along_H A a).2
  have d := (ordinary_range A u).1
  have b := (ordinary_range A v).2
  omega

/-- The endpoint of a chain is one
of its original vertices, independently
of the particular link predicate. -/
theorem last_vertex {E : Event → Event → Prop} (h : Chain E p ps q) :
    vertex p ps q := by
  induction h with
  | nil => exact List.mem_cons_self
  | step _ _ ih => exact List.mem_cons_of_mem _ ih

/-- The displacement needed at p.154
compares y₀ to xₙ rather than x₀ to xₙ.
This bound handles uncut H and P₁ with
nonnegative initial address. The final
address may be in the extended germ range. -/
theorem nonnegative_base (a : rawTo A y p n) (o : oneBase A p ps)
    (v : vertex p ps q) (k : 0 ≤ addrAt A y) :
    q.x-y.x < 3*(s.Q:ℤ)*s.B := by
  have t : addrAt A q < 3*s.Q := (atCell A q).addr.property.2
  simpa only [one_mul] using
    difference_lt A ((along_H A a).1.trans (o q v)) (a := 1) (b := 3*s.Q) (by omega)

/-- For ordinary endpoints either sign
of y₀'s address suffices. -/
theorem ordinary_base (a : rawTo A y p n) (o : oneBase A p ps)
    (v : vertex p ps q) (u : ordinary A y) (w : ordinary A q) :
    q.x-y.x < 3*(s.Q:ℤ)*s.B := by
  have t := (ordinary_range A w).2
  have b := (ordinary_range A u).1
  simpa only [one_mul] using
    difference_lt A ((along_H A a).1.trans (o q v)) (a := 1) (b := 3*s.Q) (by omega)

end
end Gacs.Paper.Fifteen
