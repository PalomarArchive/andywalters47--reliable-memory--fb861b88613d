module

public import Gacs.Printed.S07.Conditions

/-! §7.2. The literal inequality (7.11), restricted to a finite
family of finite-valued selectors inside a bounded closed interval.
These cases suffice to test the printed claim. -/

@[expose] public section

namespace Gacs.Printed.Seven
open Gacs Gacs.Paper

open MeasureTheory ProbabilityTheory
open Gacs.Strong (Word Triple Table Path Past Runs line localRow rowLaw Row mapLaw)
open scoped ENNReal Classical
noncomputable section

variable {Ω α : Type}

abbrev Clock (Ω : Type) := Time → MeasurableSpace Ω

def stopping (A : Clock Ω) (σ : Ω → Time) :=
  ∀ t, MeasurableSet[A t] {w | σ w ≤ t}

def atStop (A : Clock Ω) (σ : Ω → Time) (E : Set Ω) :=
  ∀ t, MeasurableSet[A t] (E ∩ {w | σ w ≤ t})

structure Interval where
  lo : Time
  hi : Time
  positive : 0 < lo
  ordered : lo ≤ hi

structure Selector (A : Clock Ω) (J : Interval) (α : Type) where
  atDate : Ω → Time
  choose : Ω → Condition α
  stop : stopping A atDate
  lies : ∀ w, J.lo ≤ atDate w ∧ atDate w ≤ J.hi
  finite : (Set.range choose).Finite
  known : ∀ D : Set (Condition α), atStop A atDate (choose ⁻¹' D)
  future : ∀ w, ∀ z ∈ region (choose w).2, atDate w ≤ z.2 ∧ z.2 ≤ J.hi

variable {A : Clock Ω} {J : Interval}

/-- Every deterministic date is a stopping time. -/
theorem fixed_stop (A : Clock Ω) (u : Time) : stopping A (fun _ => u) := by
  intro t
  by_cases le : u ≤ t <;> simp [le]

/-- At a fixed stopping date, measurability is exactly ordinary
measurability at that date. -/
theorem fixed_event (inc : Monotone A) (u : Time) (E : Set Ω) :
    atStop A (fun _ => u) E ↔ MeasurableSet[A u] E := by
  constructor
  · intro h
    simpa using h u
  · intro h t
    by_cases le : u ≤ t
    · simpa [le] using inc le E h
    · simp [le]

def fixed (A : Clock Ω) (J : Interval) (u : Time)
    (t : J.lo ≤ u ∧ u ≤ J.hi) (c : Condition α)
    (h : ∀ z ∈ region c.2, u ≤ z.2 ∧ z.2 ≤ J.hi) : Selector A J α where
  atDate _ := u
  choose _ := c
  stop := fixed_stop _ _
  lies _ := t
  finite := Set.finite_singleton c |>.subset (by rintro _ ⟨_,rfl⟩; exact rfl)
  known D t := by by_cases e : c ∈ D <;> simp [Set.preimage,e,fixed_stop A u t]
  future _ := h

def branch (inc : Monotone A) (J : Interval) (u : Time)
    (t : J.lo ≤ u ∧ u ≤ J.hi) (E : Set Ω) (m : MeasurableSet[A u] E)
    (c d : Condition α) (hc : ∀ z ∈ region c.2, u ≤ z.2 ∧ z.2 ≤ J.hi)
    (hd : ∀ z ∈ region d.2, u ≤ z.2 ∧ z.2 ≤ J.hi) : Selector A J α where
  atDate _ := u
  choose w := if w ∈ E then c else d
  stop := fixed_stop _ _
  lies _ := t
  finite := (Set.finite_singleton d).insert c |>.subset (by
    rintro _ ⟨w,rfl⟩
    by_cases h : w ∈ E <;> simp [h])
  known D := by
    rw [fixed_event inc]
    have e : (fun w => if w ∈ E then c else d) ⁻¹' D =
        (E ∩ {w | c ∈ D}) ∪ (Eᶜ ∩ {w | d ∈ D}) := by
      ext w
      by_cases h : w ∈ E <;> simp [h]
    rw [e]
    exact (m.inter (by by_cases h : c ∈ D <;> simp [h])).union
      (m.compl.inter (by by_cases h : d ∈ D <;> simp [h]))
  future w := by split; exact hc; exact hd

variable {ι : Type} [MeasurableSpace Ω] (T : Tests Ω α)

def jointEvent (s : Finset ι) (C : ι → Selector A J α) :=
  {w | ∀ i ∈ s, w ∈ g T ((C i).choose w)}

def bill (s : Finset ι) (C : ι → Selector A J α) (w : Ω) :=
  ∏ i ∈ s, b T ((C i).choose w).1

def printed711 (μ : Measure Ω) (A : Clock Ω) :=
  ∀ (J : Interval) {ι : Type} (s : Finset ι) (C : ι → Selector A J α),
    (∀ w, disjointWindows s (fun i => (C i).choose w)) →
    ∀ H, earlier A J.lo H →
      μ (H ∩ jointEvent T s C) ≤ μ H * ∫⁻ w, bill T s C w ∂μ

end
end Gacs.Printed.Seven
