module

public import Gacs.Paper.S17.RankLoss

/-! 17.2 → Crossing.steady. Use the actual Healing load to pay for successive donor deaths. Leave a visibly bounded tail and retain the exact earlier-contact alternative. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
open Gap15 (Protocol ClearClock near loadAt)
variable {s : Level} {S D : Type} {A : Scene s S D} {x y : ℤ} {Y : Set ℤ} {j : Bool}
    {a b u v d t : Time} {f : Gap15.Fields A} {q n : ℕ} {w : Purging A}

/-- Reserve one complete priority Die clock per lower donor. -/
def roomFor (A : Scene s S D) (t d : Time) (n : ℕ) :=
  d + (n:Time)*(266*A.M.P.upper) ≤ t

/-- Every strictly smaller observed load fits even after a full expenditure
of the current priority clock. -/
theorem roomFor.lower (h : roomFor A t d n) {i : Time} (e : i ≤ d)
    {k : ℕ} (small : k < n) : roomFor A t (i+266*A.M.P.upper) k := by
  unfold roomFor at h ⊢
  have cast : (k:Time) + 1 ≤ (n:Time) := by exact_mod_cast small
  have z := add_le_add e (mul_le_mul_of_nonneg_right cast (show 0 ≤ 266*A.M.P.upper from zero_le))
  rw [add_mul,one_mul,add_comm (_*_)] at z
  rw [add_assoc]
  exact z.trans h

namespace RepairInterval
variable (r : RepairInterval A Y a t)
    (p : Protocol f) (c : ClearClock f q) (cost : t < a+(q:Time)*A.M.P.lower)
include r p c cost

/-- Suppose there is no recorded return contact. Then every member observed
at a strictly smaller rank survives up to any deadline that pays its own
lower ranks. Previously present members are the only survival assumption. -/
theorem retain (positive : positiveArms f) (life : LifeRules A p.kill) (fast : priorityKill f w)
    (none : ¬newContact f Y a t) (k : ℕ) :
    ∀ x ∈ Y, ∀ b, a ≤ b → member A x b → loadAt f ⟨x,b⟩ < k →
      ∀ d, b ≤ d → roomFor A t d (loadAt f ⟨x,b⟩) → MemberRun A x b d := by
  induction k with
  | zero => exact fun _ _ _ _ _ h => (Nat.not_lt_zero _ h).elim
  | succ k ih =>
    intro x x₀ b ab m small d bd due
    have T : d ≤ t := le_self_add.trans due
    by_cases old : member A x a
    · exact (r.initial x₀ old (ab.trans bd) T).during ab bd le_rfl
    obtain ⟨u,v,j,av,grant⟩ := restoration r.ground p.table (r.tests _ x₀) (r.youngAt _ x₀)
      (bd.trans T) m ⟨a,⟨le_rfl,ab⟩,old⟩
    refine ⟨r.ground,bd,?_,fun _ h => (r.tests _ x₀).check (Or.inl rfl)
      (ab.trans h.1) (h.2.trans T)⟩
    intro y h
    by_contra gone
    obtain ⟨i,bi,iy,sw,gone',prior⟩ := firstExit r.ground.regular.right r.ground.regular.finite
      (x:=x) (P:=fun z => (A.F z).kind = .member) h.1 m gone
    let depth := loadAt f ⟨x,b⟩
    have z : 0 < depth := by
      unfold depth
      rw [r.number x₀ grant av (bd.trans T) p c cost]
      exact Nat.succ_pos _
    have id₀ := iy.trans h.2
    have time : i+266*A.M.P.upper ≤ t := le_self_add.trans (due.lower id₀ z)
    have ind : beneath f Y a (i+266*A.M.P.upper) depth := by
      intro y y₀ g ag live h₀
      exact ih y y₀ g ag.1 live (lt_of_lt_of_le h₀ (Nat.le_of_lt_succ small))
        _ ag.2 (due.lower id₀ h₀)
    exact none (r.contact p c cost positive life fast x₀ grant av time le_rfl ind bi le_rfl sw gone' prior)

/-- For a whole repair interval, one common reserve suffices, irrespective
of the number of sites or the number of simultaneous grants. -/
theorem retain_all (positive : positiveArms f) (life : LifeRules A p.kill) (fast : priorityKill f w)
    (time : d + 11438*A.M.P.upper ≤ t) :
    newContact f Y a t ∨
    ∀ x ∈ Y, ∀ b ∈ Set.Icc a d, member A x b → MemberRun A x b d := by
  by_cases h : newContact f Y a t
  · exact .inl h
  right
  intro x x₀ b ab m
  have small : loadAt f ⟨x,b⟩ < healSpan+1 := (f.repair (A.h x b)).healing.isLt
  apply r.retain p c cost positive life fast h (healSpan+1) x x₀ b ab.1 m small d ab.2
  have k : (loadAt f ⟨x,b⟩:Time) ≤ 43 := by
    have eq : healSpan = 43 := by decide
    rw [eq] at small
    exact_mod_cast Nat.le_of_lt_succ small
  have y := add_le_add_right (mul_le_mul_of_nonneg_right k (show 0 ≤ 266*A.M.P.upper from zero_le)) d
  rw [← mul_assoc 43,show (43:Time)*266 = 11438 by norm_num] at y
  exact y.trans time

end RepairInterval

end
end Gacs.Paper.Seventeen
