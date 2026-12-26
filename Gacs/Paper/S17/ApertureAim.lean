module

public import Gacs.Paper.S17.ApertureClear

/-! §17.2. Select a proof sweep using the printed tie and the inclusive inward exception. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}
/-- An actual right-side Member offer can aim toward the left
only up to and including the central Δ allowance. -/
theorem right_limit {s : Level} {z : Repair s} (h : canGive z true) :
    z.addr.val ≤ center s + (delta:ℤ) := by
  have ok := h.2.2.1
  simp only [directionOK,towards,ite_true,abs_le] at ok
  omega

namespace Chain
variable {r : Rims j.s} {u : Time}

/-- The regular right donor is observed one upper dwell
earlier, to cover the read of the very first grant. -/
def rightLip (j : Stage p d) (x : ℤ) (r : Rims j.s) (a b : Time) :=
  ∀ w, a < w+j.s.high → w ≤ b →
    member j.A (Seventeen.baseAt j.A x r.R) w ∧
    (j.fields.repair (j.h (Seventeen.baseAt j.A x r.R) w)).addr.val = (r.R:ℤ)

/-- In a rightward proof sweep the opposite lip is
strictly out of range. Neither direction of grant can
then have crossed the last edge of the tested strip. -/
theorem no_return (f : funded j.s) (wall : rightLip j x r a b)
    (way : r.rightward = true) (wide : 0 < r.R) (stop : u ≤ b)
    (hit : entryEdge j.A x a u (r.R-1)) : False := by
  obtain ⟨w,wu,wake,_⟩ := hit
  rw [Nat.sub_add_cancel wide] at wake
  rcases wake with ⟨step,z,zw,lag,gift⟩|⟨step,_⟩
  · have give := (gift.issued step.new (j.protocol f).heal).2.2.1
    rw [forward_site,Nat.sub_add_cancel wide] at give
    have bound := right_limit give
    change (j.fields.repair (j.h (Seventeen.baseAt j.A x r.R) z)).addr.val ≤
      center j.s + (delta:ℤ) at bound
    rw [(wall z (step.later.trans lag) (zw.le.trans (wu.trans stop))).2] at bound
    simp [Rims.rightward,bound.not_gt] at way
  have any : a < a+j.s.high := lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered)
  exact step.old a le_rfl step.later (wall a any (step.later.le.trans (wu.trans stop))).1

end Chain
end Stage

end
end Gacs.Paper.Frontier
