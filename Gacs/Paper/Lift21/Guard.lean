module

public import Gacs.Paper.Lift21.Select
public import Gacs.Paper.Lift21.StripCost

/-! C ← 21.11. Match the actual second-switch reading in the trajectory with the priced event of the §20.3 reserve. -/

@[expose] public section

namespace Gacs.Paper.Lift21

open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section

variable (f : Layout) (n : ℕ)
def byFinish : Time := start f n + 2*(upper f.R (n+1):Time)

/-- A 10.16 test anchored in the first two upper periods has
its entire active history in the padded 21.14 rectangle. -/
theorem guard_dates {a t : Time} (l : start f n ≤ a) (r : a ≤ byFinish f n)
    (v : Ten.active (upper f.R n) a t) :
    t ≤ (endDate f n:Time) ∧
      (endDate f n:Time) < t + Ysize f n*(upper f.R n:Time) := by
  have u := large_factors f.large n
  have p : upper f.R n ≤ upper f.R (n+1) :=
    Nat.le_mul_of_pos_right _ (show 0 < hiFactor f.R n by omega)
  have g : Ysize f n * upper f.R n = (C₂+(Twelve.span₀+2+6)+3)*upper f.R (n+1) := by
    rw [Ysize,show upper f.R (n+1) = upper f.R n * hiFactor f.R n from rfl]
    ring
  obtain ⟨h,z⟩ := v
  rw [← Nat.cast_mul,g,endDate,start_next]
  unfold byFinish at r
  have pp : (upper f.R n:Time) ≤ upper f.R (n+1) := Nat.cast_le.mpr p
  rw [← NNReal.coe_le_coe] at l r pp z
  rw [← NNReal.coe_lt_coe] at h
  rw [← NNReal.coe_le_coe,← NNReal.coe_lt_coe]
  norm_num [C₂,Twelve.span₀] at *
  constructor <;> linarith [(show (upper f.R n:ℝ) ≤ upper f.R (n+1) by exact_mod_cast p),(Nat.cast_nonneg (α := ℝ) (upper f.R n))]

variable {b : Bottom} {c : ℝ} (m : Trial b c) (u : Orbit b) (x : ℤ)
    {w : Sample b} {r : Request}

/-- The result actually observed in the second switch, with the
two timing and occupancy guards required by 10.16. -/
def reading (w : Sample b) (r : Request) :=
  (start b.plan n:Time) ≤ anchorTime r ∧ anchorTime r ≤ byFinish b.plan n ∧
  ∃ s t, Ten.dates12 (layer u n).L (rob u m n).P (hist u n w) r.2.1
    (anchorTime r) s t ∧ (layer u n).L.present (hist u n w r.2.1 t) ∧
    (layer u n).L.rand (hist u n w r.2.1 t) = r.1

/-- The spatial footprint of a future payment is the footprint
of the entire 10.16 test, including its earlier cleanliness guard. -/
theorem footprint (h : exposure b.plan n r ⊆ zone b.plan n x) {y : ℤ}
    (e : y ∈ Ten.I (B b.plan.R n) r.2.1 false) :
    left b.plan n x ≤ y ∧ y < right b.plan n x := by
  have u : (0:Time) < upper b.plan.R n := Nat.cast_pos.mpr (scales_pos b.plan.large n).2.2
  exact h (a := (y,anchorTime r + 3*(upper b.plan.R n:Time)))
    ⟨e,lt_add_of_pos_right _ (by positivity),le_rfl⟩

section
variable {b : Bottom} {c : ℝ} {m : Trial b c} {u : Orbit b} {n : ℕ}
    {x : ℤ} {w : Sample b} {r : Request}

/-- All three reads of a reserved point see the direct clear
rectangle by 21.12, without a cleanliness assumption on another strip. -/
theorem LocalInput.clear_at (e : LocalInput m u n x w)
    (f : exposure b.plan n r ⊆ zone b.plan n x)
    (l : (start b.plan n:Time) ≤ anchorTime r) (z : anchorTime r ≤ byFinish b.plan n) :
    Ten.clear (layer u n).L (B b.plan.R n) (upper b.plan.R n)
      (hist u n w) r.2.1 (anchorTime r) false := by
  rintro t a ⟨i,v,bad⟩
  obtain ⟨yl,yr⟩ := footprint n x f v
  obtain ⟨tl,tr⟩ := guard_dates b.plan n l z a
  apply e.clean i yl yr t tl tr
  rw [← e.level.1.2, Ten.damage_iff]
  exact bad

end

/-- The guard is proved from the physical strip. The bad choice
is consequently a paid computation of the same started path. -/
theorem read_event (e : LocalInput m u n x w)
    (h : exposure b.plan n r ⊆ zone b.plan n x) (k : reading n m u w r) :
    w ∈ compEvent u m n (.rand r.1) r.2.1 (anchorTime r) := by
  obtain ⟨l,z,d⟩ := k
  exact ⟨e.init,e.clear_at h l z,d⟩

variable {H : Set (Sample b)} {N : ℕ}
    (p : Schedule b n (zone b.plan n x) N H)

def adverseAt (w : Sample b) (i : Fin N) :=
  ∃ j r, p.ask w (i,j) = some r ∧ reading n m u w r

/-- On each relevant path the extension retains the indicated
request and therefore pays the witnessed adverse observation. -/
theorem paid_read (v : w ∈ H) (e : LocalInput m u n x w) {i : Fin N}
    (k : adverseAt n m u x p w i) :
    ∃ j, w ∈ faults m u n p.draws i j := by
  obtain ⟨j,r,d,g⟩ := k
  refine ⟨j,r.1,r.2.1,anchorTime r,?_,read_event n m u x e (p.inside w v _ r d) g⟩
  change Schedule.issueAt b.plan n (p.issued (i,j) w) = _
  rw [p.preserved _ v,d]
  rfl

end
end Gacs.Paper.Lift21
