module

public import Gacs.Paper.S17.ScarSurvey

/-! §17.2(1–3). The pre-Finish condition in any later service interval follows for all pitches bracketed by the two genuine sides. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

namespace RecoveryWindow.Urgent
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b) {r : Rims j.s}
include q

/-- Two real surviving sides at 22 dwells suffice to exclude
last-age nonmembers from the whole opening. The deadline
does not assume either side still exists 11,215 dwells later. -/
theorem interior_age (f : funded j.s) (c : e.Flanks a v r)
    (left : 0 < r.L) (right : r.R < j.s.Q) (inL : r.L ≤ k) (inR : k < r.R)
    (date : t ∈ Set.Icc (v+11215*j.s.high) (v+60000000*j.s.high))
    (other : ¬member j.A (Seventeen.baseAt j.A e.y k) t)
    (live : (j.A.F (j.A.h (Seventeen.baseAt j.A e.y k) t)).kind.live) :
    (j.A.F (j.A.h (Seventeen.baseAt j.A e.y k) t)).age.val + 6463 < j.s.U-1 := by
  let y := Seventeen.baseAt j.A e.y
  have date₀ : v+22*j.s.high ∈ Set.Icc a (v+22*j.s.high) :=
    ⟨le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans le_self_add)),le_rfl⟩
  have s₀ : member j.A (y r.L-j.M.B) (v+22*j.s.high) := by
    rw [show y r.L-(j.M.B:ℤ)=Nineteen.place j.s e.y (r.L-1) by
      unfold y Seventeen.baseAt Nineteen.place
      rw [Nat.cast_sub left,show j.A.M.B = j.M.B from rfl,show j.s.B=j.M.B from rfl]
      push_cast;ring]
    exact (c.life _ (by omega) (Or.inl (by omega))).live _ date₀
  have s₁ : member j.A (y r.R) (v+22*j.s.high) :=
    (c.life r.R right (Or.inr le_rfl)).live _ date₀
  have le₀ : e.y ≤ y r.L := le_add_of_nonneg_right (by positivity)
  have le₁ : y r.R ≤ e.y + (j.s.Q:ℤ)*j.M.B :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast right.le) (by positivity)) _
  have narrow : y r.R ≤ y r.L+(delta:ℤ)*j.M.B := by
    have small := r.middle left right
    unfold y Seventeen.baseAt
    rw [add_assoc,show j.A.M.B=j.M.B from rfl,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by omega) (by positivity)) _
  have hit : y k ∈ Set.Ico (y r.L) (y r.R) := by
    have pos : 0 < (j.A.M.B:ℤ) := by exact_mod_cast j.A.M.width
    exact ⟨add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast inL) pos.le) _,
      add_lt_add_right (mul_lt_mul_of_pos_right (by exact_mod_cast inR) pos) _⟩
  exact q.no_old f le₀ le₁ narrow s₀ s₁ hit date live other

/-- This supplies the actual age clause of RepairSite, even if
both occupied pieces have already advanced by the Purge date. -/
theorem interior_service (f : funded j.s) (c : e.Flanks a v r)
    (left : 0 < r.L) (right : r.R < j.s.Q) {u : Time} {r' : Rims j.s}
    (later : v+5515*j.s.high ≤ u) (last : j.warmEnd u r' ≤ v+60000000*j.s.high)
    (inL : r.L ≤ r'.L) (inR : r'.R ≤ r.R) :
    ∀ k, r'.L ≤ k → k < r'.R →
      Seventeen.young j.A (Seventeen.baseAt j.A e.y k) (purged j.A u) (j.warmEnd u r') := by
  intro k kl kr t d₀ d₁ other live
  have begin₀ : v+11215*j.s.high ≤ purged j.A u := by
    rw [show v+11215*j.s.high=v+5515*j.s.high+5700*j.s.high by ring]
    exact add_le_add_left later _
  exact (Nat.le_add_right _ _).trans_lt
    (q.interior_age f c left right (inL.trans kl) (kr.trans_le inR)
      ⟨begin₀.trans d₀,d₁.trans last⟩ other live)
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
