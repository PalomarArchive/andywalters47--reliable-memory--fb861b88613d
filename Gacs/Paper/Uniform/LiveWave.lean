module

public import Gacs.Paper.Uniform.LiveRunCost
public import Gacs.Paper.S17.Wave

/-! Clean §19.5 consumer of the §13.3 wave in a unit-rate
physical period. Addresses are measured from the start of
one colony. The 65-call skew and the 132-call increment
give the actual dates used by the old-neighbor proofs. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Twelve Seventeen Template
noncomputable section

variable (s : Level) (i : ℤ)

def inside (s : Level) (i : ℤ) := 0 ≤ i ∧ i < s.Q
def skew := 65 * Turn.dist s i
def date (a : ℕ) := 132*a + skew s i
def count (t : ℕ) := (t - skew s i) / 132

theorem sides (h : inside s i) : skew s i ≤ 65*s.Q := by
  unfold skew Turn.dist center
  unfold inside at h
  omega

theorem near {j : ℤ} (h : i-1 ≤ j ∧ j ≤ i+1) :
    skew s i ≤ skew s j + 65 ∧ skew s j ≤ skew s i + 65 := by
  unfold skew Turn.dist
  omega

theorem date_count (a : ℕ) : count s i (date s i a) = a := by
  unfold count date
  omega

theorem last_count {a : ℕ} (h : 0 < a) : count s i (date s i a-1) = a-1 := by
  unfold count date
  omega

theorem count_lt {t : ℕ} (h : t < 132*s.U) : count s i t < s.U := by
  unfold count
  omega

theorem next_read {t : ℕ} {j : ℤ} (a : i-1 ≤ j ∧ j ≤ i+1) :
    count s i t ≤ count s j (t-1)+1 ∧ count s j (t-1) ≤ count s i t + 1 := by
  have b := near s i a
  unfold count
  omega

variable (r : Fin 3)

def origin := s.compute + r.val * Eval.span s
def offset (t : ℕ) := count s i t - origin s r

theorem room : origin s r + Eval.span s ≤ s.process ∧
    origin s r + Eval.span s + s.Q < s.U := by
  have v : r.val * Eval.span s ≤ 2*Eval.span s :=
    Nat.mul_le_mul_right _ (show r.val ≤ 2 by omega)
  have p : s.process = s.compute + s.compute := rfl
  unfold origin
  have z : 3*Eval.span s ≤ s.compute := by unfold Eval.span; omega
  have f : s.process + s.Q < s.U := by
    have u := (stages s).1
    unfold Level.U Level.stop Level.growing
    omega
  omega

theorem active {t : ℕ} (a : origin s r ≤ count s i t)
    (b : count s i t < origin s r + Eval.span s) :
    s.compute ≤ count s i t ∧ count s i t < s.process ∧
    (count s i t - s.compute) % Eval.span s = offset s i r t ∧
    (count s i t - s.compute) / Eval.span s = r.val := by
  have h : 0 < Eval.span s := by omega
  have u := (room s r).1
  have lo : s.compute ≤ origin s r := Nat.le_add_right _ _
  have hi : offset s i r t < Eval.span s := by unfold offset; omega
  refine ⟨by omega,by omega,?_⟩
  have e : count s i t - s.compute = offset s i r t + Eval.span s * r.val := by
    rw [Nat.mul_comm]; unfold offset origin; unfold origin at a; omega
  rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,Nat.add_mul_div_left _ _ h,
    Nat.div_eq_of_lt hi,zero_add]
  exact ⟨rfl,rfl⟩

end
end Gacs.Paper.Uniform.Live.Desk.Wave

