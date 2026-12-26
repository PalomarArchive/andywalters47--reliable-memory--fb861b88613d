module

public import Gacs.Paper.Gap15.ClockBodyEnd

/-! G · §16.4 → §20.2. An initial warm row and one lower dwell of clearance before it pay for every guard used in the early clock proof. This derives the guards from the original geometry, including both growth arms. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {i : ℕ}


theorem pitch_dry (dry : j.clearBand o u b)
    (early : u+j.s.high ≤ a) (late : a ≤ b) (warm : j.warmRow o a b) :
    j.pitchGuard o a b := by
  have mem : members j.r j.h o a := warm a ⟨le_rfl,late⟩
    (lt_add_of_pos_right _ (mul_pos (by norm_num) (j.M.P.pos.trans_le j.M.P.ordered)))
  intro k on t date
  apply Fourteen.cover
  rintro w lo hi ⟨z,loc,bad⟩
  have lb : u < w+3*j.s.high := by
    change t < w+4*j.s.high at lo
    rw [show w+4*j.s.high = w+3*j.s.high+j.s.high by ring] at lo
    exact lt_of_add_lt_add_right ((early.trans date.1).trans_lt lo)
  exact dry z (j.within_arm (j.row_resident mem on) loc) w lb
    (hi.trans (add_le_add_left date.2 _)) bad

/-- The input describes two dwells of members and a single
interior clock, with no reference to a chosen route or price. -/
def warmBefore (o : ℤ) (a b : Time) (i : ℕ) :=
  0 < i ∧ i+1 < j.s.Q ∧ j.warmRow o a b ∧
    ∀ v ∈ Set.Ico a b, j.belowAt o i v

theorem body_warm_gate (f : Gap15.funded j.s)
    (dry : j.clearBand o u b) (early : u+j.s.high ≤ a) (late : a ≤ b)
    (init : j.warmBefore o a b i) : j.BodyStrip o a b i :=
  ⟨f,⟨init.1,init.2.1⟩,
    fun z r t l h => dry z r t ((le_self_add.trans early).trans_lt l) h,
    j.pitch_dry dry early late init.2.2.1,init.2.2.1,init.2.2.2⟩

end Stage

end
end Gacs.Paper.Frontier
