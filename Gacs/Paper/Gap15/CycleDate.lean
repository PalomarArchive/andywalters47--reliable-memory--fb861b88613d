module

public import Gacs.Paper.Gap15.CycleRun
public import Gacs.Paper.Control.Put

/-! §19.7 → §17.2. Identify the one physical call per site and work period at which the control decision has to be supplied. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Turn

open MeasureTheory Eleven Twelve Thirteen Fourteen Control
open Ten (Input)
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {x : ℤ} {i : Input (Control.S s)} {m k d t : ℕ} {j : Bool}

variable {b : Bool} {y : ℤ} {v w : D s} {r : ℤ → Control.S s}

/-- The field written by the computation is separate from
the control trajectory, even at an actual Finish. -/
theorem Cycling.install (g : Cycling b x t v) (d : Decision) :
    Cycling b x t (Control.put v d) := by
  have a : v.kind ≠ .vac := by simp [g.here]
  rw [Control.put,ite_eq_right a]
  exact ⟨g.here,g.site,g.age,g.live,g.bit,g.cold,g.phase,g.deep,g.awake⟩

/-- Time just after the last old-age vote. This is an
absolute physical call number, starting with the first
post-initial state at call one. -/
def arrival (s : Level) (x : ℤ) (k : ℕ) :=
  65 * dist s x + 132 * (s.U * k + s.process)

/-- Entering Process from another age occurs only on the
actual last vote of the corresponding repetition. -/
theorem entering (n : clockAt s x (t+1) = s.process)
    (p : clockAt s x t ≠ s.process) :
    clockAt s x t + 1 = s.process ∧ ∃ k, t+1 = arrival s x k := by
  have A := (wave_clock (dist s x) t).2.1
  have z := stages s
  unfold clockAt at n p ⊢
  have moved : laps (dist s x) (t+1) = laps (dist s x) t + 1 := by
    rw [A] at n ⊢
    split_ifs at * <;> first | rfl | contradiction
  have old : laps (dist s x) t % s.U + 1 = s.process := by
    rw [moved,Cycling.after_one] at n
    split at n <;> omega
  refine ⟨old, laps (dist s x) (t+1) / s.U,?_⟩
  have u := Nat.div_add_mod (laps (dist s x) (t+1)) s.U
  rw [n] at u
  rw [arrival,u]
  unfold laps at moved ⊢
  omega

/-- A call that remains in Process cannot simultaneously
be the vote gate. -/
theorem still (a : clockAt s x (t+1) = s.process)
    (p : clockAt s x t + 1 ≠ s.process) : clockAt s x t = s.process :=
  Classical.byContradiction fun h => p (entering a h).1

end
end Gacs.Paper.Seventeen.Turn
