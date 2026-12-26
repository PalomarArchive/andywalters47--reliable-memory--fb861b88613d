module

public import Gacs.Strong.Rectangles

/-! DRAFT for review. Not installed, not adopted, and not proved.
Gács, math/0003117v2, Theorem 3.1 (pp. 20-21) with

* the wide noise class: any law, Markov or not, that meets the conditional
  product bounds `Rectangles` (Definition 2.19 extended to random tables);
* the finite-space clause, with the bound the proof on pp. 219-220 supports: a
  term that grows with time (the printed one has no time factor), and a term
  N^(-c) for a ring that never organises, which p. 219 states but p. 220 drops.

The definitions below are statements. The theorems are only the checks that
the draft implies today's `Strong.Target`, plus one estimate about coins. -/

@[expose] public section

namespace Gacs.Strong.Full
open MeasureTheory
open scoped Classical
noncomputable section

/-- The ring of N cells, with the same neighbour order as `line`. -/
def ring (N : ℕ) : View (ZMod N) := fun x => (x-1, x, x+1)

/-- (3.2). The base of the logarithm only changes the constant c. -/
def h0 (N : ℕ) (c : ℝ) : ℝ := c ^ Real.sqrt (Real.log N)

variable {q d : ℕ}

/-- The finite-space bound: the infinite-space error, plus the chance N^(-c)
that the ring fails to organise, plus a chance of total loss that accumulates
over n steps. See `RingEnd.lean` for the three estimates. -/
def RingAccurate (F : Field q d) (s : Word d) (c c₂ C ε : ℝ) (N : ℕ)
    (μ : Measure (Path (ZMod N) q)) : Prop :=
  ∀ (x : ZMod N) (n : ℕ), 0 < n →
    μ.real {w | read F (w n x) ≠ s} < (n : ℝ) ^ (-c) + C * (N : ℝ) ^ (-c) + C * ε + C * n * ε ^ h0 N c₂

/-- One table, one field, one starting letter per message, and one set of
constants serve the line and every ring that is large enough. -/
def RemembersAll (P : Table q) (F : Field q d) (c : ℝ) : Prop :=
  ∃ (C δ c₂ : ℝ) (N₀ : ℕ), 0 < C ∧ 0 < δ ∧ δ ≤ 1 ∧ 1 < c₂ ∧ 0 < N₀ ∧
  ∀ s : Word d, ∃ a : Word q, read F a = s ∧
  ∀ ε : ℝ, 0 < ε → ε ≤ δ →
    (∀ μ, Rectangles line P a ε μ → Accurate F s c C ε μ) ∧
    ∀ N, N₀ ≤ N → ∀ μ, Rectangles (ring N) P a ε μ → RingAccurate F s c c₂ C ε N μ

/-- Stage 1: the infinite line with the wide noise class. -/
def LineTarget : Prop :=
  ∀ c : ℝ, 1 < c → ∃ (q d : ℕ) (P : Table q) (F : Field q d), Wider line P F c

/-- Stage 2: the whole of Theorem 3.1, with the finite clause corrected. -/
def FullTarget : Prop :=
  ∀ c : ℝ, 1 < c → ∃ (q d : ℕ) (P : Table q) (F : Field q d), RemembersAll P F c

/-- The full statement contains stage 1. -/
theorem full_line (h : FullTarget) : LineTarget := by
  intro c hc
  obtain ⟨q,d,P,F,C,δ,_,_,hC,hδ,h1,_,_,spec⟩ := h c hc
  refine ⟨q,d,P,F,C,δ,hC,hδ,h1,fun s => ?_⟩
  obtain ⟨a,start,ok⟩ := spec s
  exact ⟨a,start,fun ε l r => (ok ε l r).1⟩

/-- Stage 1 implies the statement the project is proving now. -/
theorem line_target (h : LineTarget) : Strong.Target := by
  intro c hc
  obtain ⟨q,d,P,F,w⟩ := h c hc
  exact ⟨q,d,P,F,wider_suffices w⟩

/-- So the full statement implies it too. -/
theorem full_target (h : FullTarget) : Strong.Target := line_target (full_line h)

/-- The ring clause is never empty: laws of the wide class exist there. -/
theorem ring_laws (N : ℕ) [NeZero N] (P : Table q) (a : Word q) {ε : ℝ} (h : 0 ≤ ε) :
    ∃ μ, Rectangles (ring N) P a ε μ := rectangles_exist (ring N) P a ε h

/-- Growth step under wide noise. If every pattern of k coins has probability
at most p^k, then any one pattern (all k coins good) has at least the rest. -/
theorem pattern_floor {k : ℕ} (f : (Fin k → Bool) → ℝ) {p : ℝ}
    (total : ∑ v, f v = 1) (cap : ∀ v, f v ≤ p ^ k) (v : Fin k → Bool) :
    1 - (2^k - 1) * p ^ k ≤ f v := by
  have e := Finset.add_sum_erase Finset.univ f (Finset.mem_univ v)
  have b : ∑ u ∈ Finset.univ.erase v, f u ≤ (2^k - 1) * p ^ k := by
    refine (Finset.sum_le_card_nsmul _ _ _ (fun u _ => cap u)).trans_eq ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ v),nsmul_eq_mul]
    simp
  linarith

/-- For up to four coins and a coin bias at most 1/529 this floor is at least what
the present proof uses: its ticket 9/16 leaves (7/16)^k. S11 `bias_tiny` keeps
the coin bias of every level below 1/R², and 23 ≤ R, hence the 529. -/
theorem four_coins {k : ℕ} (hk : k ≤ 4) {ε : ℝ} (h0 : 0 ≤ ε) (h : ε ≤ 1/529) :
    ((7:ℝ)/16)^k ≤ 1 - (2^k - 1) * (1/2+ε)^k := by
  have m : (1/2+ε)^k ≤ (531/1058 : ℝ)^k := pow_le_pow_left₀ (by linarith) (by linarith) k
  have s : (0:ℝ) ≤ 2^k - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have t := mul_le_mul_of_nonneg_left m s
  have g : ((7:ℝ)/16)^k ≤ 1 - (2^k - 1) * (531/1058 : ℝ)^k := by
    interval_cases k <;> norm_num
  linarith

end
end Gacs.Strong.Full
#print axioms Gacs.Strong.Full.full_target
#print axioms Gacs.Strong.Full.pattern_floor
#print axioms Gacs.Strong.Full.four_coins
#print axioms Gacs.Strong.Full.ring_laws
