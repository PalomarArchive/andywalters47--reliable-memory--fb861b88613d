module

public import Gacs.Paper.S17.Relight.ShoulderBias

/-! §17.2. Reduce the failed-contact test to displacement from the
real last intact row. The test explicitly consumes a phase matching
that row. This is available on the synchronous clean clock trace.
It is still a hypothesis for a general recovery interval. -/

@[expose] public section

namespace Gacs.Paper
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open Eleven Twelve Thirteen Fourteen Fifteen Nineteen Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Seventeen.Turn
variable {s : Level} {x y : ℤ} {n : ℕ}

/-- Actual high finite ages, measured on the same wave 41 apart,
cannot involve different wraps if they are within 41 of each other. -/
theorem common_turn (far : y = x+41) (l : 0 < clockAt s x n)
    (r : 0 < clockAt s y n)
    (d : clockAt s x n ≤ clockAt s y n+41)
    (e : clockAt s y n ≤ clockAt s x n+41)
    (large : 63 ≤ s.U) : arrivedTogether s x y n := by
  have g {a : ℤ} (p : 0 < clockAt s a n) : 65*dist s a ≤ n := by
    by_contra! late
    simp [clockAt,laps,Nat.sub_eq_zero_of_le late.le] at p
  refine ⟨g l,g r,?_⟩
  have diff : laps (dist s x) n ≤ laps (dist s y) n+21 ∧
      laps (dist s y) n ≤ laps (dist s x) n+21 := by
    clear l r d e large
    subst y
    unfold laps dist
    omega
  have c := Nat.mod_add_div (laps (dist s x) n) s.U
  have f := Nat.mod_add_div (laps (dist s y) n) s.U
  unfold clockAt at d e
  rcases lt_trichotomy (laps (dist s x) n / s.U) (laps (dist s y) n / s.U) with q|q|q
  · have less := Nat.mul_le_mul_left s.U (Nat.succ_le_of_lt q)
    rw [Nat.mul_succ] at less
    omega
  · exact q
  have less := Nat.mul_le_mul_left s.U (Nat.succ_le_of_lt q)
  rw [Nat.mul_succ] at less
  omega

end Seventeen.Turn

namespace Frontier.Stage
open Gap15 Turn
variable {p : Design} {η : ℝ} {j : Stage p η} {x : ℤ} {k i : ℕ}
  {a b v : Time}

namespace Chain

/-- No cut is permitted on an ordinary row. Every traversed
edge contributes at most one age step. -/
theorem connected_age {s : Level} {row : ℕ → Cell s} {m n : ℕ}
    (g : onePeriodOn true row s.Q) (le : m ≤ n) (on : n < s.Q) :
    (row m).age.on ≤ (row n).age.on+(n-m) ∧
    (row n).age.on ≤ (row m).age.on+(n-m) := by
  induction n,le using Nat.le_induction with
  | base => omega
  | succ n h ih =>
    have e := g.2 n on
    have r := ih (by omega)
    unfold commonOn layerOn at e
    omega

theorem older {s : Level} {row : ℕ → Cell s} {m n : ℕ}
    (g : onePeriodOn true row s.Q) (h : m < s.Q) (u : n < s.Q)
    (lo : m ≤ n+41) (hi : n ≤ m+41) (late : 150024 ≤ (row m).age.on) :
    0 < (row n).age.on := by
  rcases le_total m n with e|e
  · have d := connected_age g e u
    omega
  have d := connected_age g e h
  omega

/-- Pair at the last intact row. Agreement only on the two measured
clocks is needed. The phase need not explain any corrupted entry. -/
def entered (j : Stage p η) (x : ℤ) (k : ℕ) (b : Time) (n : ℕ) :=
  let row := stateRow j.r j.h x b
  (row (k-20)).age.on = clockAt j.s (k-20:ℕ) n ∧
  (row (k+21)).age.on = clockAt j.s (k+21:ℕ) n

/-- Signed excess earned by a shoulder between the intact start b
and actual examination z. -/
def net (j : Stage p η) (x : ℤ) (b z : Time) (k : ℕ) : ℤ :=
  ((plate j x z k).age.on:ℤ)-(stateRow j.r j.h x b k).age.on

end Chain
namespace RecoveryWindow.Urgent
open Chain
variable {e : j.RecoveryWindow} {r : Rims j.s} (q : e.Urgent i v a b)
include q

/-- A high incident with an observed synchronous phase has paid
both arrivals. No bound on its subsequent service clocks is used. -/
theorem arrived (shape : e.Rising r v b)
    (lo : r.L ≤ k+1) (hi : k < r.R) {n : ℕ} (h : entered j e.y k b n)
    (large : 63 ≤ j.s.U) :
    arrivedTogether j.s (k-20:ℕ) (k+21:ℕ) n := by
  have l := shape.L
  have w := shape.R
  have le := shape.gap
  have d := r.middle (by omega) (by omega)
  change r.R-r.L ≤ 21 at d
  have u := (q.land.base b ⟨le_self_add.trans q.land.near.le,le_rfl⟩).1.2.1
  have g := connected_age (s:=j.s) (m:=k-20) (n:=k+21) u (by omega) (by omega)
  have left := shape.rise (r.L-1) (by unfold lip flank;omega)
  have right := shape.rise r.R (by unfold lip flank;omega)
  have l' := older (s:=j.s) (n:=k-20) u (by omega) (by omega) (by omega) (by omega) left
  have r' := older (s:=j.s) (n:=k+21) u (by omega) (by omega) (by omega) (by omega) right
  obtain ⟨f,g'⟩ := h
  apply common_turn (by omega) _ _ _ _ large <;> omega


/-- If §20.2 did not get the required dwells on a cleared scar,
the historical pair has accumulated more than 20 relative steps
since the last intact observation, at every matching phase. -/
theorem lit_from_net (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (shape : e.Rising r v b)
    (held : e.planted r a (v+51458*j.s.high))
    (empty : ∀ n, r.L ≤ n → n < r.R →
      ¬member j.A (Seventeen.baseAt j.A e.y n) (v+51190*j.s.high))
    (timeline : let d := rounds j.A (purged j.A (v+45490*j.s.high)) r.length
      let h := net j e.y b (d+2773*j.s.high)
      ∀ k, r.L ≤ k+1 → k < r.R →
      Duel j e.y k d (j.observeAt (v+45490*j.s.high) r) →
        (∃ n, entered j e.y k b n) ∧ |h (k-20) - h (k+21)| ≤ 20) :
    e.lit v := by
  apply q.lit_of_bias f init big shape held empty
  intro d k l h open₀
  obtain ⟨⟨n,w⟩,price⟩ := timeline k l h open₀
  refine ⟨n,q.arrived shape l h w ((by decide : 63 ≤ 2000000).trans open₀.range.le),?_⟩
  unfold offsetAt Turn.bias
  dsimp only
  rw [← w.1,← w.2]
  exact price

end RecoveryWindow.Urgent
end Frontier.Stage
end
end Gacs.Paper
