module

public import Gacs.Paper.S17.Skim

/-! §17.2(1). Select an actual crossing of the damaged interval on a trace to a surviving cell. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground)
open Gap15 (Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t b : Time}

open Fifteen
variable {p₀ p₁ : Event} {I : Set ℤ}

/-- The last outside step has a real vertex on each side.
Keep the entire suffix for the successor relation in 17.1. -/
theorem last_crossing (h : reachesPoint A p₀ p₁)
    (ext : p₀.x ∉ I) (inside : p₁.x ∈ I) :
    ∃ z w, p₀.t ≤ z.t ∧ z.x ∉ I ∧ w.x ∈ I ∧ link A z w ∧ reachesPoint A w p₁ := by
  obtain ⟨ps,c⟩ := h
  induction c with
  | nil => exact (ext inside).elim
  | @step y z w ps k l ih =>
    by_cases ix : z.x ∈ I
    · exact ⟨y,z,le_rfl,ext,ix,k,_,l⟩
    obtain ⟨p,q,d,h⟩ := ih ix inside
    exact ⟨p,q,(Fifteen.displacement A _ _ k).1.trans d,h⟩

/-- For a horizontal step the owner may be attested only by
the two earlier held letters. A parent is live at its own date. -/
theorem entering_live (h : link A p₀ p₁) (diff : p₀.x ≠ p₁.x)
    (start : a < p₀.t) :
    ∃ u, a < u ∧ u ≤ p₀.t ∧ (atCell A ⟨p₀.x,u⟩).kind.live := by
  have prior (v : S) (old : leftValue A.h p₀.x p₀.t v) (alive : (A.F v).kind.live) :
      ∃ u, a < u ∧ u ≤ p₀.t ∧ (atCell A ⟨p₀.x,u⟩).kind.live := by
    obtain ⟨b,lt,z⟩ := old
    obtain ⟨u,late,early⟩ := exists_between (max_lt start lt)
    refine ⟨u,(le_max_left _ _).trans_lt late,early.le,?_⟩
    change (A.F (A.h p₀.x u)).kind.live
    rwa [z u ((le_max_right _ _).trans_lt late) early]
  rcases h with l | (⟨_,_,k,_⟩ | ⟨e,_,k,_⟩) | l
  · exact (diff l.1).elim
  · rcases k with g | ⟨v,_,x,_,l⟩
    · exact ⟨p₀.t,start,le_rfl,g.1⟩
    exact prior v x l.1
  · rcases k with g | ⟨_,v,_,x,l⟩
    · exact ⟨p₀.t,start,le_rfl,g.2.1⟩
    rw [e] at x
    exact prior v x l.2.1
  exact ⟨p₀.t,start,le_rfl,(parent_link A _ _ l).2.2.1⟩

/-- Trace vertices retain their exact congruence class at
pitch B, even when intermediate time or origin is different. -/
theorem trace_mod (h : reachesPoint A p₀ p₁) : (A.M.B:ℤ) ∣ p₁.x-p₀.x := by
  obtain ⟨ps,k⟩ := h
  induction k with
  | nil => simp
  | @step x y z ps e _ ih =>
    rw [show z.x-x.x=z.x-y.x+(y.x-x.x) by ring]
    apply dvd_add ih
    rcases e with l | (⟨_,u,_⟩ | ⟨_,u,_⟩) | ⟨_,_,j,u,_⟩
    · simp [l.1]
    · simp [u]
    · simp [u]
    cases j <;> simp [u,Ten.shift]

end
end Gacs.Paper.Seventeen
