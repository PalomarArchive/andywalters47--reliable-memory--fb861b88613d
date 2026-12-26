module

public import Gacs.Paper.Gap15.ActualGlue
public import Gacs.Paper.S17.MemberLine
public import Gacs.Paper.S15.Cut

/-! G → §15.17. An interior member on a still-live column cannot have crossed Finish in a short lookback. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d) {x y : ℤ} {r : Bool} {a b u v t : Time} {i k : ℕ}

open Seventeen.Locus
variable {m : ℕ}

/-- Reverse the sign of a one-unit age displacement. -/
theorem reverse_amount {s : Level} {x y : Age s} (e : |offset x y| ≤ 1) :
    |offset y x| ≤ 1 := by
  have : NeZero s.U := ⟨by have := long_age s; omega⟩
  have z : ((offset x y:ℤ):ZMod s.U) = (y.val:ZMod s.U) - (x.val:ZMod s.U) :=
    (Eight.representative _).2.2
  rw [abs_le] at e
  have v : offset x y = 0 ∨ offset x y = -1 ∨ offset x y = 1 := by omega
  rcases v with h|h|h
  · rw [(offset_zero x y).mp h,(offset_zero _ _).mpr rfl]; decide
  · rw [h,Int.cast_neg,Int.cast_one] at z
    unfold Fourteen.offset
    rw [←neg_sub,←z,neg_neg,Eight.amod_one (long_age s)]; decide
  rw [h,Int.cast_one] at z
  unfold Fourteen.offset
  rw [←neg_sub,←z,Eight.amod_neg_one (long_age s)]; decide

/-- Back across a surviving switch, a member one more step
inside the age range must already have been a member. -/
theorem prior_member (fund : Gap15.funded j.s) {z w : j.L.S}
    (h : liveChange j.A z w) (mem : (j.A.F w).kind = .member)
    (age : away (j.A.F w).toCell (m+1)) :
    (j.A.F z).kind = .member ∧ away (j.A.F z).toCell m := by
  have old : (j.A.F z).kind = .member := by
    rcases (j.table fund).switch _ _ h with hold|finish
    · exact hold.1.trans mem
    have zero := (finish_survives finish h.2.2).2.1
    exact False.elim (by have := age.1; omega)
  obtain ⟨i,c,k⟩ := j.allowed h.1
  have k₀ : i.center.2.kind = .member := by rw [c]; exact old
  have e := j.unit_on k k₀ mem
  rw [c] at e
  change |offset (j.A.F z).age (j.A.F w).age| ≤ 1 at e
  have y := ordinary_upper e
  have x := ordinary_upper (reverse_amount e)
  refine ⟨old,?_⟩
  unfold away at age ⊢
  unfold reverseCut at x y
  omega

/-- Work back the exact number of paid switches. -/
theorem paid_members (fund : Gap15.funded j.s) {n : ℕ} {w : ℕ → j.L.S}
    (trans : ∀ i < n, liveChange j.A (w i) (w (i+1)))
    (mem : (j.A.F (w n)).kind = .member)
    (age : away (j.A.F (w n)).toCell (m+n)) :
    (j.A.F (w 0)).kind = .member ∧ away (j.A.F (w 0)).toCell m := by
  induction n with
  | zero => exact ⟨mem,age⟩
  | succ n ih =>
    obtain ⟨past,deep⟩ := j.prior_member fund (trans n (Nat.lt_succ_self _)) mem
      (m:=m+n) (by rw [add_assoc]; exact age)
    exact ih (fun i l => trans i (Nat.lt_succ_of_lt l)) past deep

end Stage
end
end Gacs.Paper.Frontier
