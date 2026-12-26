module

public import Gacs.Paper.Uniform.LiveWaveDates

/-! §19.5. Follow the actual old left neighbor back one
physical switch at each column. The last read of the
capture age lies well inside the assigned bit's interval
even with the outward clock skew. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Twelve Seventeen Template
noncomputable section

variable (s : Level) (i : ℤ)

theorem retreat (j : ℕ) :
    skew s i ≤ skew s (i-j) + 65*j ∧ skew s (i-j) ≤ skew s i + 65*j := by
  unfold skew Turn.dist
  omega

variable (r : Fin 3) (g : Geometry) (k : ℕ)

def stamp := date s i (origin s r + Desk.begin s + g.middle k + 1)-1
def moment (j : ℕ) := stamp s i r g k - j
def base := origin s r + Desk.begin s

theorem stamp_age : count s i (stamp s i r g k) = base s r + g.middle k := by
  unfold stamp count date base
  omega

theorem speed (j : ℕ) :
    base s r + g.middle k ≤ count s (i-j) (moment s i r g k j) + j ∧
    count s (i-j) (moment s i r g k j) ≤ base s r + g.middle k + j := by
  have a := retreat s i j
  unfold moment stamp date count base
  omega

variable (a : inside s i) (b : 6*s.Q ≤ Eval.unit s)
  (k₀ : k < 3*g.word) (d : g.duration ≤ s.Q)

include k₀ in
theorem interior (j : ℕ) (e : j ≤ g.hops k) :
    j < g.middle k ∧ g.middle k + j < g.duration := by
  have x := g.distance k k₀
  have u := Nat.mul_le_mul_right g.slot k₀
  rw [Nat.succ_mul] at u
  unfold Geometry.middle Geometry.duration Geometry.slot at *
  omega

include d k₀ in
theorem channel (j : ℕ) (e : j ≤ g.hops k) :
    base s r < count s (i-j) (moment s i r g k j) ∧
    count s (i-j) (moment s i r g k j) < base s r + s.Q := by
  have c := interior g k k₀ j e
  have f := speed s i r g k j
  omega

include a b d k₀ in
theorem trail (j : ℕ) (e : j ≤ g.hops k) :
    0 < moment s i r g k j ∧ moment s i r g k j < loadAt s i r ∧
    prelude s (i-j) r ≤ moment s i r g k j := by
  have c := interior g k k₀ j e
  have f := speed s i r g k j
  have u := sides s i a
  have m := (stages s).1
  unfold prelude date count base Desk.begin at *
  unfold moment stamp loadAt startAt date Desk.begin
  unfold moment stamp date Desk.begin at f
  omega

theorem index (j : ℕ) :
    offset s (i-j) r (moment s i r g k j) - Desk.begin s =
      count s (i-j) (moment s i r g k j) - base s r := by
  unfold offset base
  omega

end
end Gacs.Paper.Uniform.Live.Desk.Wave

