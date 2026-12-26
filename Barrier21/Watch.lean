module

public import Barrier21.Collapse

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Barrier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Gap15 Seventeen Seventeen.Locus
open Stage Stage.Doom WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Damage
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {s : Level}
    {a b c d h l p q r t u v w z : Time} {m n i k : ℕ} {e : j.New} {D : Bool}

theorem huge (j : MachineStage g) : 7000000000*j.s.high ≤ halfRead j.s :=
  mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show 7000000000 ≤ j.s.Q by have := stockWidth j;omega)) zero_le

namespace Collapse
variable (h₀ : Collapse j o c r v l b)
include h₀

theorem before : c < b :=
  h₀.start.ge.trans_lt ((add_le_add_right (mul_le_mul_of_nonneg_right
    (by norm_num : (2:Time) ≤ 2817) zero_le) _).trans_lt h₀.warm)

theorem floor : 4*j.s.high ≤ b := (mul_le_mul_of_nonneg_right
    (by norm_num : (4:Time) ≤ 2817) zero_le).trans (le_add_self.trans h₀.warm.le)

theorem warmup : l+10*j.s.high+2*j.s.high ≤ b := by
  rw [add_assoc,←add_mul]
  exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans h₀.warm.le

theorem end_dry : spreadEnd j.s b ≤ dryEnd j.s r := by
  have pos := positive j.s
  have lo := h₀.date
  unfold spreadEnd dryEnd
  rify at pos lo ⊢;linarith only [pos,lo]

theorem finish : dryEnd j.s r ≤ v := by
  have d : dryEnd j.s r ≤ r+halfRead j.s := add_le_add_right
    (le_trans (mul_le_mul_of_nonneg_right (by norm_num : (6900000000:Time) ≤ 7000000000) zero_le)
      (huge j)) _
  exact d.trans (half_end h₀.gap.toGapDates)

theorem span (endAt : t ≤ dryEnd j.s r) (limit : t ≤ expiry j.s b) :
    Doom.Span j o b t ∧ j.pitchGuard o b t :=
  Doom.watch (funds j) (j.outer_rim h₀.dry) (h₀.start.le.trans_lt h₀.before)
    endAt limit h₀.closed.row.1 h₀.closed.closed h₀.closed.cold

theorem early (last : LastStamp j o c v) : r ≤ expiry j.s b := by
  by_contra! earlier
  have low := h₀.before.le.trans (le_self_add : b ≤ b+j.s.high)
  obtain ⟨row,safe⟩ := h₀.span (earlier.le.trans le_self_add) le_rfl
  have gap : GapDates j o (b+j.s.high) v := by
    have stop := h₀.gap.finish
    have bound := last.recent
    refine ⟨bound.trans (add_le_add_left low _),earlier.le.trans (le_self_add.trans stop),?_⟩
    intro t past late hit
    exact row.hole past.le late.le safe (Ridge.Sprout.stamped hit.2.2 (half_in j.s))
  exact (h₀.gap.first _ low gap).not_gt (le_self_add.trans_lt earlier)

theorem paid : Doom.Span j o b (spreadEnd j.s b) ∧ j.pitchGuard o b (spreadEnd j.s b) := by
  apply h₀.span h₀.end_dry
  unfold spreadEnd Doom.expiry
  rw [two_halves]
  exact add_le_add le_self_add
    ((mul_le_mul_of_nonneg_right (by norm_num : (6000000000:Time) ≤ 7000000000) zero_le).trans
      ((huge j).trans le_self_add))

theorem young (site : i < j.s.Q) :
    Seventeen.young j.A (Seventeen.baseAt j.A o i) b (spreadEnd j.s b) := by
  obtain ⟨a,eq⟩ := exists_add_of_le (le_add_self.trans h₀.warmup)
  rw [add_comm] at eq
  have al := le_of_add_le_add_right (h₀.warmup.trans eq.le)
  have ready : 2*j.s.high ≤ a := (mul_le_mul_of_nonneg_right
    (by norm_num : (2:Time) ≤ 10) zero_le).trans (le_add_self.trans al)
  have past : a+j.s.high < b := by
    rw [eq,two_mul]
    exact add_lt_add_right (lt_add_of_pos_right _ (positive j.s)) _
  have size : spreadEnd j.s b ≤ a+reachSpan j.s := by
    unfold spreadEnd reachSpan
    rw [eq,add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show 2+6000000000 ≤ 10000000*j.s.Q by have := stockWidth j;omega)) zero_le) _
  have bank := (checked_from h₀.dry).paid al h₀.end_dry ready size
  let x := Splice.pitch j o i
  obtain ⟨col,see⟩ := bank.check i site x (by simp [x])
  intro t start stop absent live
  by_contra! age
  have old : Mature (atCell j.A ⟨x,t⟩) 0 := ⟨live,absent,age.trans (Nat.le_refl _)⟩
  have prior := (col.short stop).old_role (j.table (funds j)) j.orders
    (stop.trans size) old (Nat.zero_le _) past start (see b ⟨le_self_add.trans past.le,start.trans stop⟩)
  exact prior.2 (h₀.closed.row.1.2.2 i site).2

end Collapse

end
end Gacs.Paper.Frontier.Cradle.Glass.Barrier
