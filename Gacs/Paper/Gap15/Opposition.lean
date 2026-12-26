module

public import Gacs.Paper.Gap15.Counter

/-! G → 15.12. Use the same oriented arm account on the other side. Pay separate, nonoverlapping Grow.passive intervals. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D}
    {u v a b : Time} {p q : Tip s}

/-- A complete boundary move via Control and Heal cannot move
the adjusted endpoint into the gap. The physical coordinate may
have changed. -/
theorem Motion.base_le {d : Stay A p u v} (e : Motion d q) : base p ≤ base q := by
  cases e with
  | outward z => simp [base,Revival.tip]
  | back _ h _ => exact h.le
  | beyond g => exact g.le.trans (le_add_of_nonneg_right (by positivity))

/-- Opposing edge oriented into its own domain, so motion into
the gap is a decrease. A growth step spends a previously unused
interval between consecutive launches. Healing uses no new interval. -/
inductive Against (A : Scene s S D) (p : Tip s) (u : Time) (q : Tip s) (v : Time) : Prop
  | heal {a b : Time} {d : Stay A p a b} (z : Motion d q) (t : u ≤ v)
  | lost (k : p.x ≤ q.x) (h : base p ≤ base q) (t : u ≤ v)
  | grow (fromBase : p.debt = 0) (one : q.x = p.x-1) (clock : Wait A u v)

/-- The first opposing growth step may have started before the
observation. All subsequent growth steps must be priced. -/
structure Refill (A : Scene s S D) (a b : Time) (advance : ℤ) where
  length : ℕ
  edge : ℕ → Tip s
  spent : ℕ → Time
  first : a ≤ spent 0
  last : spent length ≤ b
  steps : ∀ i < length, Against A (edge i) (spent i) (edge (i+1)) (spent (i+1))
  visible : advance ≤ (edge 0).x-(edge length).x+1

/-- Tally all charged growth steps and all healing fluctuations,
without treating repeated outward excursions as new displacement. -/
theorem Refill.tally {z : ℤ} (p : Refill A a b z) (n : ℕ) (l : n ≤ p.length) :
    ∃ i : ℕ, a+i*((growDelay-1:ℕ)*s.low) ≤ p.spent n ∧
      base (p.edge 0) ≤ base (p.edge n)+i := by
  induction n with
  | zero => exact ⟨0,by simpa using p.first,by simp⟩
  | succ n ih =>
    obtain ⟨i,h,k⟩ := ih (by omega)
    have m := p.steps n l
    cases m with
    | heal v e =>
      have u := v.base_le
      exact ⟨i,h.trans e,by omega⟩
    | lost _ g t => exact ⟨i,h.trans t,by omega⟩
    | grow e j v =>
      refine ⟨i+1,?_,?_⟩
      · rw [Nat.cast_succ,add_mul,one_mul,←add_assoc]
        exact (add_le_add_left h _).trans v.length
      · unfold base at k ⊢
        omega

/-- The full opposing excursion can include at most one free
launch and the depth of one unfinished healing segment. -/
theorem Refill.cost {z : ℤ} (p : Refill A a b z) :
    ∃ i : ℕ, a+i*((growDelay-1:ℕ)*s.low) ≤ b ∧ z ≤ (i:ℤ)+healSpan+1 := by
  obtain ⟨i,r,e⟩ := p.tally _ le_rfl
  have h := p.visible
  have k := debt_bound (p.edge p.length)
  unfold base at e
  exact ⟨i,r.trans p.last,by omega⟩

end
end Gacs.Paper.Gap15
