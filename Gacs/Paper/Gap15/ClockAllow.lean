module

public import Gacs.Paper.Gap15.ClockLift
public import Gacs.Paper.Gap15.ClockIsland

/-! G · §16.4 → §20.2. Fund one clean approach and one clean continuation plus a gap. The price includes an actual pre-island observation up to 2Q dwells earlier and a full restart. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}


def stripBudget (s : Level) := s.plan.R*s.Q / 5
def hopTime (s : Level) := 2*s.Q + 36 + Stage.initialFee
def hopCost (s : Level) := crossingFee (hopTime s) (2*s.Q) (2*s.Q)
def totalCost (s : Level) := stripBudget s + hopCost s + stripBudget s

theorem fits_gap (s : Level) :
    2*totalCost s ≤ s.plan.R*s.Q ∧ 36+Stage.initialFee ≤ hopCost s := by
  have r : 9^3*(9+1) ≤ s.plan.R :=
    (Nat.mul_le_mul (Nat.pow_le_pow_left s.plan.wide _)
      (Nat.add_le_add_right s.plan.wide _)).trans s.plan.ample
  have p := Nat.mul_le_mul_right s.Q r
  have q := (stages s).1
  unfold totalCost stripBudget hopCost crossingFee hopTime Stage.initialFee
  norm_num [Seventeen.linkPrice,p₁,p₀]
  omega

theorem four_charges {dates : Finset Time} (few : dates.card ≤ 4*s.Q) :
    Stage.fuel dates ≤ stripBudget s := by
  have r : 9^3*(9+1) ≤ s.plan.R :=
    (Nat.mul_le_mul (Nat.pow_le_pow_left s.plan.wide _)
      (Nat.add_le_add_right s.plan.wide _)).trans s.plan.ample
  have p := Nat.mul_le_mul_right s.Q r
  have q := (stages s).1
  unfold Stage.fuel stripBudget
  rw [show jumpFee = 332 by decide,show Stage.initialFee = 135 by decide]
  omega

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)
variable {o : ℤ}

/-- A physical covering condition, with no chosen blocking path.
It is needed only on intervals outside the exceptional island. -/
def affordable (o : ℤ) (a b : Time) :=
  ∃ dates, j.slotted o a b dates ∧ fuel dates ≤ stripBudget j.s

theorem first_strip (dry : j.clearBand o a b) (on : j.affordable o a b)
    (k : ℕ) (hi : v ≤ b) (now : resident j.r j.h o ⟨x,v⟩)
    (soft : calm (headAt j.r j.h ⟨x,v⟩)) :
    Timed j.r j.h a ⟨x,v⟩ k (stripBudget j.s) := by
  obtain ⟨dates,f,l⟩ := on
  exact (j.slotted_read dry f k hi now soft).weaken l

theorem after_gap {r₀ : Time} (dry : j.clearBand o a b) (on : j.affordable o a b)
    (root : j.boundary o r₀ a b k (fun _ => stripBudget j.s + hopCost j.s))
    (lo : a ≤ v) (hi : v ≤ b) (now : resident j.r j.h o ⟨x,v⟩)
    (soft : calm (headAt j.r j.h ⟨x,v⟩)) :
    Timed j.r j.h r₀ ⟨x,v⟩ k (totalCost j.s) := by
  obtain ⟨dates,f,l⟩ := on
  exact (j.right_hand dry f root lo hi now soft).weaken (Nat.add_le_add_left l _)

end Stage

end
end Gacs.Paper.Frontier
