module

public import Gacs.Paper.S10.Atomic

/-! Every deterministic clause of Condition 10.16 is
pointwise for the discrete bottom simulation. On a clear
direct window, the coin clause reads a fixed actual update. -/

@[expose] public section

namespace Gacs.Paper.Ten

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

open Seven (Paths MarkedRule Det Rand attach timeMark fair)
open Gacs.Strong (Word Triple Table line localRow)
variable {q : ℕ}


open Seven (attempt)
variable {Tr : MarkedRule q} {w : Paths (q+1)} {x : ℤ} {a : Time} {j : Bool}

/-- A date in a protected window has an occupied central
site. This includes any anchor and the date one period later. -/
theorem occupied_time (f : clear (base q) 1 1 (mark Tr w) x a j) {u : Time}
    (t : active 1 a u) : (base q).present (mark Tr w x u) :=
  f.good (center_in (by decide) x j) t

/-- The σ₀ premise is false inside either kind of clear
window at the lowest level. -/
theorem no_date0 (f : clear (base q) 1 1 (mark Tr w) x a j) (v : Time) :
    ¬date0 (base q) one (mark Tr w) x a v :=
  fun d => d.1 (occupied_time f (active_after le_self_add
    (add_le_add_right (by norm_num [one]) a)))

def broken (Tr : MarkedRule q) (w : Paths (q+1)) (x : ℤ) (a : Time) (i : Computation) :=
  violation (base q) (baseTr Tr) 1 one (mark Tr w) x a i

variable (m : timeMark Tr)
include m

/-- On all paths, failed computations, births and nonbirths
and violations of the dwell bounds are excluded wherever
the requisite guard is true. This is 10.16(b) through (f). -/
theorem prohibited {i : Computation} (other : ∀ j, i ≠ .rand j) :
    ¬broken Tr w x a i := by
  rintro ⟨f,d⟩
  cases i with
  | rand b => exact other b rfl
  | dwell => exact base_dwell m f (center_in (by decide) x false) (Or.inl d)
  | legalComp =>
    obtain ⟨u,v,p,e⟩ := d
    rw [(actual_dates m f p).2] at e
    exact e (base_legal f)
  | legalBirth =>
    obtain ⟨v,p,_⟩ := d
    exact no_date0 f _ p
  | newborn =>
    obtain ⟨v,p,_⟩ := d
    exact no_date0 f _ p
  | trans =>
    rcases d with ⟨u,v,p,e⟩|⟨y,l,z⟩
    case inr =>
      have hit : y ∈ I 1 x true := by
        rw [in_I]
        simp only [ite_true]
        rw [abs_le] at l
        omega
      exact base_dwell m f hit (Or.inr z)
    obtain ⟨rfl,rfl⟩ := actual_dates m f p
    exact e (base_atomic f)
  | noBirth =>
    exact d.2.1 a le_rfl le_self_add (occupied_time f (active_after le_rfl le_self_add))

/-- On the direct protected event the second switch has
the actual next coin. Its date is determined before any draw. -/
theorem coin_iff (b : Bool) :
    broken Tr w x a (.rand b) ↔
    clear (base q) 1 1 (mark Tr w) x a false ∧ Rand (w (attempt a+1) x) = b := by
  constructor
  · rintro ⟨f,u,v,d,c⟩
    refine ⟨f,?_⟩
    rw [(actual_dates m f d).2,← Nat.cast_succ] at c
    change Rand (mark Tr w x (↑(attempt a+1 : ℕ))).1 = b at c
    rwa [keep_time,hold,Nat.floor_natCast] at c
  · rintro ⟨f,c⟩
    refine ⟨f,_,_,base_dates m f,?_⟩
    change Rand (mark Tr w x (↑(attempt a)+1)).1 = b
    rwa [← Nat.cast_succ,keep_time,hold,Nat.floor_natCast]

end
end Gacs.Paper.Ten
