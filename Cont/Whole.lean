module

public import Cont.Erosion

/-! The whole row with protected true ends. A break which exists at the end is followed back through time. The part on
each side of this moving break is a row of `Erosion`, seen from its open side. So after a fixed time a row is complete
or empty. There is no assumption on where a break is, whether it stays there, or in which direction a repair goes. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Erosion
open scoped Classical
noncomputable section

/-- One local event in a row of slots 0,…,Q-1. Slot 0 is protected on its left and slot Q-1 on its right. -/
inductive Event (Q : ℤ) (a b : Row) : Prop
  | idle : b.cell = a.cell → b.link = a.link → b.gave = a.gave → b.took = a.took → Event Q a b
  | mark (i z) : a.cell i = some z → b.cell = Function.update a.cell i (some ⟨z.lev,true⟩) →
      b.link = a.link → b.gave = a.gave → b.took = a.took → Event Q a b
  /-- Clearing a mark or releasing a load. Neither side is exposed, and no partner has a higher load. -/
  | clear (i z l) : a.cell i = some z → (i < Q-1 → a.link i) → (0 < i → a.link (i-1)) →
      (∀ w, a.cell (i+1) = some w → w.lev ≤ z.lev) → (∀ w, a.cell (i-1) = some w → w.lev ≤ z.lev) →
      b.cell = Function.update a.cell i (some ⟨l,false⟩) → b.link = a.link → b.gave = a.gave → b.took = a.took →
      Event Q a b
  /-- A cell with an open side dies. A donor does not give while the partner behind it is dying. So a partner of the
  dying cell which has given away from it is already marked when its child still has a higher load. -/
  | die (i) : a.cell i ≠ none → ((i < Q-1 ∧ ¬a.link i) ∨ (0 < i ∧ ¬a.link (i-1))) →
      (a.link i → a.link (i+1) → a.gave (i+1) → ∀ z w, a.cell (i+1) = some z → a.cell (i+2) = some w →
        0 < z.lev → z.lev < w.lev → z.mark = true) →
      (a.link (i-1) → a.link (i-2) → a.took (i-2) → ∀ z w, a.cell (i-1) = some z → a.cell (i-2) = some w →
        0 < z.lev → z.lev < w.lev → z.mark = true) →
      b.cell = Function.update a.cell i none → (∀ j, b.link j ↔ a.link j ∧ j ≠ i ∧ j ≠ i-1) →
      (∀ j, b.gave j ↔ a.gave j ∧ j ≠ i ∧ j ≠ i-1) → (∀ j, b.took j ↔ a.took j ∧ j ≠ i ∧ j ≠ i-1) → Event Q a b
  | give (i z) : a.cell i = some z → z.mark = false → z.lev < top → a.link (i-1) → a.cell (i+1) = none →
      b.cell = Function.update a.cell (i+1) (some ⟨z.lev+1,false⟩) → b.link i →
      (∀ j, j ≠ i → j ≠ i+1 → (b.link j ↔ a.link j)) → b.gave i → (∀ j, j ≠ i → (b.gave j ↔ a.gave j)) →
      b.took = a.took → Event Q a b
  | back (i z) : a.cell i = some z → z.mark = false → z.lev < top → a.link i → a.cell (i-1) = none →
      b.cell = Function.update a.cell (i-1) (some ⟨z.lev+1,false⟩) → b.link (i-1) →
      (∀ j, j ≠ i-1 → j ≠ i-2 → (b.link j ↔ a.link j)) → b.took (i-1) → (∀ j, j ≠ i-1 → (b.took j ↔ a.took j)) →
      b.gave = a.gave → Event Q a b
  /-- Two neighbouring cells become partners. -/
  | join (i) : a.cell i ≠ none → a.cell (i+1) ≠ none → b.cell = a.cell →
      (∀ j, b.link j ↔ a.link j ∨ j = i) → b.gave = a.gave → b.took = a.took → Event Q a b

/-- The part up to slot k. -/
def upto (a : Row) (k : ℤ) : Row := ⟨fun i => if i ≤ k then a.cell i else none,fun i => a.link i ∧ i < k,
  fun i => a.gave i ∧ i < k,a.took⟩

theorem upto_sound {Q k : ℤ} {a : Row} (h : Sound Q a) : Sound Q (upto a k) := by
  constructor
  · intro i on; exact h.low i (by simp only [upto] at on; split at on <;> simp_all)
  · intro i on; exact h.high i (by simp only [upto] at on; split at on <;> simp_all)
  · intro i l; simpa [upto,l.2.le] using h.left i l.1
  · intro i l; simpa [upto,show i+1 ≤ k by have := l.2; omega] using h.right i l.1
  · intro i z on; exact h.load i z (by simp only [upto] at on; split at on <;> simp_all)

/-- Unmarked, and open or below a higher partner on its left. -/
def WaitingLeft (a : Row) (i : ℤ) : Prop :=
  ∃ z, a.cell i = some z ∧ z.mark = false ∧ (¬a.link (i-1) ∨ ∃ w, a.cell (i-1) = some w ∧ z.lev < w.lev)
def StruckLeft (a : Row) (i : ℤ) : Prop := ∃ z, a.cell i = some z ∧ z.mark = true ∧ ¬a.link (i-1)

/-- A record of the whole row. The two timers run only at a side which is not a true end. -/
structure Whole (Q : ℤ) (M D : ℕ) (x : ℕ → Row) (T : ℕ → ℕ) (N : ℕ) : Prop where
  sound : ∀ t ≤ N, Sound Q (x t)
  event : ∀ t < N, Event Q (x t) (x (t+1))
  wait : ∀ i t u, i < Q-1 → t ≤ u → u ≤ N → (∀ w, t ≤ w → w < u → Waiting (x w) i) → T u ≤ T t+M
  fall : ∀ i t u, i < Q-1 → t ≤ u → u ≤ N → (∀ w, t ≤ w → w < u → Struck (x w) i) → T u ≤ T t+D
  waitLeft : ∀ i t u, 0 < i → t ≤ u → u ≤ N → (∀ w, t ≤ w → w < u → WaitingLeft (x w) i) → T u ≤ T t+M
  fallLeft : ∀ i t u, 0 < i → t ≤ u → u ≤ N → (∀ w, t ≤ w → w < u → StruckLeft (x w) i) → T u ≤ T t+D

/-- 45·Q chains, each of 44 mark times and 44 deaths. -/
def erosionTime (Q : ℤ) (M D : ℕ) : ℕ := ((top+2)*Q.toNat)*((top+1)*(M+D))

/-- The same row read from the right. -/
def flip (Q : ℤ) (a : Row) : Row := 
  ⟨fun i => a.cell (Q-1-i),fun i => a.link (Q-2-i),fun i => a.took (Q-2-i),fun i => a.gave (Q-2-i)⟩

/-- The laws are not contradictory, and the first alternative is real. A complete quiet row obeys them for ever. -/
def healthy (Q : ℤ) : Row :=
  ⟨fun i => if 0 ≤ i ∧ i < Q then some ⟨0,false⟩ else none,fun i => 0 ≤ i ∧ i < Q-1,fun _ => False,fun _ => False⟩

end
end Gacs.Paper.SteadyBirth.Erosion
