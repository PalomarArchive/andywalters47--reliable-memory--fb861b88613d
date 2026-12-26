module

public import Gacs.Paper.S15.Meter

/-! Sum the costs for 15.8(c). Retain
the excess on the actual slow stretches.
For one horizontal series there are only
two charged initial timer phases even if
the path changes columns many times. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D) (w : S → Counter p₁)
    {p q i j : Event} {ps ls hs us : List Event}

def timerAt (p : Event) := w (letter A p)

def extra : Event → List Event → ℕ
  | _,[] => 0
  | i,j::ps => excess (ageAt A i) (ageAt A j)
      (timerAt A w i) (timerAt A w j) + extra j ps

/-- A path with n links and cumulative
excess e advances its age meter by no
more than n+e. -/
theorem age_meter {E : Event → Event → Prop} (h : Chain E p ps q) :
    (p₁:ℤ)*ageProgress A p ps + used (timerAt A w q) ≤
      ps.length + used (timerAt A w p) + (extra A w p ps:ℤ) := by
  induction h with
  | nil => simp [ageProgress,extra]
  | @step p r q ps _ _ ih =>
    rw [ageProgress,extra,List.length_cons,mul_add]
    unfold ageStep excess
    omega

/-- The initial timer costs strictly
less than one whole age unit. -/
theorem partial_cost {E : Event → Event → Prop} (h : Chain E p ps q) :
    (p₁:ℤ)*ageProgress A p ps <
      ps.length + p₁ + (extra A w p ps:ℤ) := by
  have d := age_meter A w h
  have k := used_lt (timerAt A w p)
  omega

/-- For a current horizontal series,
(15.8c) holds with the precise unaccounted
positive age changes retained on both sides.
This uses no common phase for adjacent cells. -/
theorem progress_cost {E : Event → Event → Prop}
    (a : Chain E p ls i) (h : Chain (sideways A) i hs j)
    (b : Chain E j us q) (k : hs.length ≤ delta) :
    (p₁:ℤ)*ageProgress A p (ls++hs++us) + 2 + hs.length ≤
      ((ls++hs++us).length:ℤ) + p₁*(delta+2:ℤ) + extra A w p ls + extra A w j us := by
  have l := partial_cost A w a
  have u := partial_cost A w b
  have t := side_progress A h
  rw [abs_le] at t
  rw [List.append_assoc,joined_age A a,joined_age A h]
  simp only [List.length_append]
  norm_num [p₁,p₀,delta] at k l u ⊢
  omega

/-- The spare 2 plus the number of
horizontal links suffice to absorb any
additional cost up to that amount. -/
theorem bound_c {E : Event → Event → Prop}
    (a : Chain E p ls i) (h : Chain (sideways A) i hs j)
    (b : Chain E j us q) (k : hs.length ≤ delta)
    (d : extra A w p ls + extra A w j us ≤ 2 + hs.length) :
    (p₁:ℤ)*ageProgress A p (ls++hs++us) ≤
      ((ls++hs++us).length:ℤ) + p₁*(delta+2:ℤ) := by
  have e := progress_cost A w a h b k
  omega

end
end Gacs.Paper.Fifteen
