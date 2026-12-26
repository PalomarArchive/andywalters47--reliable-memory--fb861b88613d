module

public import Gacs.Paper.S14.Reentry

/-! Units on p.137. Put τ₂=(p₂+1)T• as in (12.4)
directly in the displayed age comparison, with no
rescaling, and use the actual stage lengths. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Eleven (Layout Q upper hiFactor)

variable {s : Level}

/-- The upper real-time multiplier from a level
to the next is at least RQ, whether or not the
nominal work time has extra computation charges. -/
theorem multiplier (f : Layout) (n : ℕ) :
    f.R*Q f.R n ≤ hiFactor f.R n := by
  rw [(Eleven.period_factors f.large n).2]
  exact Nat.le_add_left _ _

/-- From the third physical level, even the time of
one upper transition, in the original units, is at
least RQ current age units numerically. -/
theorem upper_long {f : Layout} (n : ℕ) (h : 2 ≤ n) :
    f.R*Q f.R n ≤ Eleven.upper f.R n := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1+1 := ⟨n-2,by omega⟩
  have b : 0 < Eleven.upper f.R k := (Eleven.scales_pos f.large k).2.2
  have a : 0 < Q f.R k := (Eleven.lengths f k).2.2.2.1
  have z : f.R ≤ Eleven.upper f.R (k+1) :=
    calc
      _ ≤ f.R*Q f.R k := Nat.le_mul_of_pos_right _ a
      _ ≤ hiFactor f.R k := multiplier f k
      _ ≤ _ := Nat.le_mul_of_pos_left _ b
  change f.R * (f.R^(k+1+2+1)) ≤ Eleven.upper f.R (k+1)*hiFactor f.R (k+1)
  rw [pow_succ]
  convert Nat.mul_le_mul z (multiplier f (k+1)) using 1
  unfold Q
  ring

/-- On every such level the literal 5λτ₂ times
any positive offset exceeds or equals the *entire*
maximum stage length of 5RQ age steps. -/
theorem margin_blocks (x : Sprout s) (r : Time) (h : 2 ≤ s.n)
    (b : 1 ≤ r) (d : x.addr.val ≠ center s) :
    (5*s.plan.R*s.Q : Time) ≤ allowance x r := by
  have g : 1 ≤ (centerDist x.toCell).toNat := by
    have gg : 0 < |x.addr.val-center s| := abs_pos.mpr (sub_ne_zero.mpr d)
    change 1 ≤ |x.addr.val-center s|.toNat
    omega
  have p : 1 ≤ ((centerDist x.toCell).toNat:Time) := by exact_mod_cast g
  have t : (s.plan.R:Time)*s.Q ≤ s.high := by
    unfold Level.high
    exact_mod_cast upper_long (f:=s.plan) s.n h
  have y : (1:Time) ≤ (p₂:Time)+1 := le_add_of_nonneg_left zero_le
  calc
    _ = 5*1*(1*((s.plan.R:Time)*s.Q))*1 := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul (mul_le_mul le_rfl b zero_le zero_le) (mul_le_mul y t zero_le zero_le) zero_le zero_le) p zero_le zero_le

/-- The age cutoff blocks every live germ attack
on a noncentral target with a properly scheduled
stage, already from level three. The size may have
changed since the start of that stage. -/
theorem noncentral (x : Sprout s) (n : GSize s) (r : Time)
    (h : 2 ≤ s.n) (b : 1 ≤ r) (d : x.addr.val ≠ center s)
    (m : x.stageEnd = stageUntil x.stageStart n) : ¬gPassive x r := by
  rintro ⟨⟨a,_⟩,v⟩
  have e : (x.stageStart.val:Time) ≤ x.age.val := by
    exact_mod_cast (show x.stageStart.val ≤ x.age.val by omega)
  have y := Nat.mul_le_mul_left s.plan.R (show n.val ≤ 5*s.Q by omega)
  rw [show s.plan.R * (5*s.Q) = 5*s.plan.R*s.Q by ring] at y
  have z : (s.plan.R:Time)*n.val ≤ 5*s.plan.R*s.Q := by exact_mod_cast y
  apply not_lt_of_ge _ v
  rw [m]
  simp only [stageUntil,Nat.cast_add,Nat.cast_mul]
  exact add_le_add e (z.trans (margin_blocks x r h b d))

end
end Gacs.Paper.Fourteen
