module

public import Cont.Leftland
public import Cont.Kindleft

/-! **The arm of a right sender fills the empty body.** As `left_arm`, from the other side: x = o-Q·B. Two conditions are new, as growth to
the right is stronger than growth to the left: no growth cell to the right stands over the body, nor a channel cell to the right in its growth
window (`still`), and none is sent from beyond the body (`west`).

WARNING, as in `Leftland`: `L : Law j.s j.M` contains the candidate rules R1-R3. This says nothing about the present machine. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {o y : ℤ} {a N m₀ m₁ n : ℕ} {t v₀ lo : Time}

/-- No strong cell to the right at this place and time. -/
def Meek (j : Stage p d) (y : ℤ) (q : Time) : Prop :=
  (j.data y q).kind ≠ .growth true ∧ ((j.data y q).kind = .channel true →
    ¬((j.data y q).core.val.growing true = true ∧ growAt j.s < (j.data y q).core.val.age.val ∧ (j.data y q).core.val.age.val ≤ stopAt j.s))

theorem left_place : o = Nineteen.place j.s o (endIx j.s false) := by
  have e := (end_on j.s false).2.2
  rw [pt_place,e]
  change o = pt j o 0
  unfold pt; ring

end
end Gacs.Paper.SteadyBirth
