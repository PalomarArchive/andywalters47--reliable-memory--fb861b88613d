module

public import Gacs.Paper.S07.Canonical
public import Gacs.Paper.S07.Products

/-! §7.3. For a discrete path with a real stopping time, the
condition selected strictly before a row is determined from the
previous rows. Rectangles are open on their lower time boundary. -/

@[expose] public section

namespace Gacs.Paper.Seven

open MeasureTheory ProbabilityTheory
open Gacs.Strong (Word Triple Table Path Past Runs line localRow rowLaw Row mapLaw)
open Wide (Noise upper Obeys)
open scoped ENNReal Classical
noncomputable section

variable {q : ℕ} {α : Type} {J : Interval}

abbrev filtration (q : ℕ) := (natural ℤ q).know

variable (S : Selector (filtration q) J α)

def ready (n : ℕ) (w : Paths q) := S.atDate w < (n:Time)

/-- The bottom of an open-closed rectangle cannot contain a point
at the very stopping date if its whole time projection is later
than or equal to that date. -/
theorem strictly_after (w : Paths q) (z) (h : z ∈ region (S.choose w).2) :
    S.atDate w < z.2 := by
  obtain ⟨u,e,l⟩ := exists_between h.2.1
  have a := S.future w (z.1,u) ⟨h.1,e,l.le.trans h.2.2⟩
  exact a.1.trans_lt l

/-- A selector which has acted before row n+1 is knowable through
row n, including the chosen value. The countable union is over
rational time thresholds strictly before n+1. -/
theorem selection_past (n : ℕ) (D : Set (Condition α)) :
    Past n {w | ready S (n+1) w ∧ S.choose w ∈ D} := by
  let t (a : ℚ) := (a:ℝ).toNNReal
  let B (a : ℚ) := S.choose ⁻¹' D ∩ {w | S.atDate w ≤ t a}
  have eq : {w | ready S (n+1) w ∧ S.choose w ∈ D} =
      ⋃ a : ℚ, ⋃ (_ : t a < (↑(n+1:ℕ) : Time)), B a := by
    ext w
    constructor
    · rintro ⟨lt,d⟩
      obtain ⟨a,ha,hb⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr
        (show S.atDate w < (↑(n+1:ℕ) : Time) from lt))
      have pos : 0 ≤ (a:ℝ) := le_trans (S.atDate w).coe_nonneg ha.le
      have le : S.atDate w ≤ t a := by
        dsimp only [t]
        rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ pos]
        exact ha.le
      exact Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr
        ⟨(Real.toNNReal_lt_iff_lt_coe pos).mpr hb,d,le⟩⟩
    · intro h
      obtain ⟨a,hs⟩ := Set.mem_iUnion.mp h
      obtain ⟨b,d,le⟩ := Set.mem_iUnion.mp hs
      exact ⟨le.trans_lt b,d⟩
  rw [eq,← past_iff]
  apply MeasurableSet.iUnion
  intro a
  apply MeasurableSet.iUnion
  intro ha
  rw [past_iff]
  have low : ⌊t a⌋₊ ≤ n := Nat.lt_succ_iff.mp ((Nat.floor_lt zero_le).mpr ha)
  have h : Past ⌊t a⌋₊ (B a) := S.known D (t a)
  exact ⟨h.1,fun w v e => h.2 w v fun j l => e j (l.trans low)⟩

/-- Whether selection has already occurred is itself predictable. -/
theorem ready_past (n : ℕ) : Past n {w | ready S (n+1) w} := by
  simpa only [Set.mem_univ,and_true] using selection_past S n Set.univ

/-- A fresh row cannot change the decision already in force at the
time just before that row. -/
theorem ready_same (n : ℕ) {w v : Paths q} (e : ∀ j ≤ n, w j = v j) :
    ready S (n+1) w ↔ ready S (n+1) v :=
  ⟨(ready_past S n).2 _ _ e,(ready_past S n).2 _ _ (fun j l => (e j l).symm)⟩

/-- The selected type and rectangle are unchanged by fresh draws
made strictly after selection. -/
theorem choice_same (n : ℕ) {w v : Paths q} (e : ∀ j ≤ n, w j = v j)
    (h : ready S (n+1) w) : S.choose v = S.choose w :=
  ((selection_past S n {S.choose w}).2 _ _ e ⟨h,rfl⟩).2

/-- The unconditional selection function has measurable fibers,
because every choice is made by the common upper time. -/
theorem choice_meas (D : Set (Condition α)) : MeasurableSet (S.choose ⁻¹' D) := by
  have h := (natural ℤ q).inside J.hi _ (S.known D J.hi)
  have e : {w | S.atDate w ≤ J.hi} = Set.univ := Set.eq_univ_of_forall fun w => (S.lies w).2
  rwa [e,Set.inter_univ] at h

/-- For any measurable quantity attached to each possible test,
selecting the actual one gives a measurable result. -/
theorem selected_meas (F : Condition α → Paths q → ℝ≥0∞) (h : ∀ c, Measurable (F c)) :
    Measurable (fun w => F (S.choose w) w) := by
  intro D m
  have e : (fun w => F (S.choose w) w) ⁻¹' D =
      ⋃ c ∈ Set.range S.choose, (S.choose ⁻¹' {c} ∩ (F c ⁻¹' D)) := by
    ext w
    constructor
    · intro l
      exact Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr ⟨⟨w,rfl⟩,rfl,l⟩⟩
    · intro l
      obtain ⟨c,u⟩ := Set.mem_iUnion.mp l
      obtain ⟨_,eq,hc⟩ := Set.mem_iUnion.mp u
      change S.choose w = c at eq
      subst c
      exact hc
  rw [e]
  exact MeasurableSet.biUnion S.finite.countable fun c _ =>
    (choice_meas S _).inter (m.preimage (h c))

end
end Gacs.Paper.Seven
