module

public import Gacs.Paper.S17.PathSample

/-! G → 16.1. Except for actual interrupted donor reads, the short search either supplies the protected coordinate or exhibits the failing physical step. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

open Fifteen Seventeen.Locus

/-- Price the number of actual crossed receipts, not only
the distance between path endpoints. -/
theorem paid_route {S D : Type} {A : Scene s S D} {p : Gap15.Fields A} {P : Set ℤ}
    (k : Return p P a x y b) (length : b ≤ a+reachSpan s) :
    25*k.length ≤ s.Q := by
  have e := paid_distance (le_of_add_le_add_left (k.expenditure.1.trans length))
  have d := k.lengthPaid.trans (Nat.add_le_add_right (load_bound p _) _)
  omega

/-- The unsupported date is charged as a missed read, a
physical exposed edge or a genuinely displaced prefix with
a nonmember or possible age-cut handover. -/
def visible {p : Design} {d : ℝ} (j : Stage p d) (o : ℤ) (i : ℕ) (a t b : Time) (m : ℕ) :=
  atIndex j.r j.h o i t ∨ decision j.A a o (Nineteen.place j.s o i) t b m

namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d)

/-- The inspection uses the actual grant and delayed-clear
writers. Bad observation dates cost at most one upper dwell
per crossed receipt over the entire scan. -/
theorem sample (f : Gap15.funded j.s) {o : ℤ} {i : ℕ}
    (inside : i < j.s.Q) (row : cohort j.r j.h o b)
    (g : Search j.s j.L j.h (Nineteen.place j.s o i) a b)
    (first : a ≤ b) :
    ∃ E : Set ℝ, volume E ≤ ENNReal.ofReal ((j.s.Q:ℝ)*j.s.high/25) ∧
      ∀ t : Time, Internal j.s a t b → (t:ℝ) ∉ E → ∀ m, visible j o i a t b m := by
  have stamped := j.at_stamp f inside row g.dry g.old first g.span
  have scan := strip_scan (r:=j.r) (c:=j.c) (M:=j.M)
    rfl rfl rfl rfl j.ground g.dry g.old g.span
  obtain ⟨k,old⟩ := rooted (j.protocol f) j.clearClock j.orders scan stamped first g.span
  have root := (scan k.old.x (k.inside g.span)).short k.dates.2
  have paid := paid_route k g.span
  obtain ⟨E,v,h⟩ := k.trace.sample (j.protocol f).table root old k.mem
  refine ⟨E,v.trans (ENNReal.ofReal_le_ofReal ?_),fun t time ok m => ?_⟩
  · have p : 25*(k.length:ℝ) ≤ j.s.Q := by exact_mod_cast paid
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 25)).mpr
    linarith [mul_le_mul_of_nonneg_right p (show 0 ≤ (j.s.high:ℝ) by positivity)]
  exact j.inspect_route f inside g time paid (h t time.first (le_self_add.trans time.before) ok)

end Stage

end
end Gacs.Paper.Frontier
