module

public import Gacs.Paper.Time19.PressureRunGoal

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section


namespace Pressure
open Control
open Ten (Input)

theorem enough (s : Level) (L : ℕ) (room : 75*(p₂+1) ≤ s.plan.R) :
    (need L:Time)*cost s ≤ stride s L/64 := by
  have unit : cost s ≤ stride s 1/64 := call_time (by decide) room
  have widths : (need L:Time) ≤ L := Nat.cast_le.mpr (by unfold need;omega)
  calc
    _ ≤ (L:Time)*(stride s 1/64) := mul_le_mul widths unit zero_le zero_le
    _ = _ := by unfold stride clockMass;push_cast;ring

variable {p : Design} {δ : ℝ} {j : Stage p δ} {x y : ℤ} {a b t u v : Time}
  {r : Bool} {L : ℕ}
variable {k : ℕ}

theorem Chain.time (h : Chain j y r a k t) :
    a ≤ t ∧ t ≤ a+(k:Time)*cost j.s := by
  induction h with
  | nil => simp
  | @step k t u v old act read bound born ih =>
    refine ⟨ih.1.trans (act.trans read).le,bound.trans ((add_le_add_left ih.2 _).trans_eq ?_)⟩
    push_cast
    ring

theorem travels {L : ℕ} (h : Chain j y r a k t) (small : k < need L)
    (room : 75*(p₂+1) ≤ j.s.plan.R) :
    Set.Icc t (t+cost j.s) ⊆ Set.Icc a (a+stride j.s L/64) := by
  rintro u ⟨left,right⟩
  refine ⟨h.time.1.trans left,right.trans ?_⟩
  calc
    _ ≤ a+(k:Time)*cost j.s+cost j.s := add_le_add_left h.time.2 _
    _ = a+((k+1:ℕ):Time)*cost j.s := by push_cast;ring
    _ ≤ _ := add_le_add_right ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr small) zero_le).trans
      (enough j.s L room)) _

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
