module

public import Cont.Ridden
public import Cont.Rootrise

/-! **No arm of low age stands for long.** An arm cell below the growth ages needs a root of low age in every 801·Q upper dwells
(`Ext.lagging`). So no conversion takes place at its row, and its row begins and runs up to the end of a stretch. In the last dwells of the
stretch the root is above the growth ages. This rules out arm cells left over from before the strip. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Stage.Pending Stage.Doom Fifteen Gap15 Control WorkBand WorkBand.Cycle
open scoped Classical ENNReal
noncomputable section

section any
variable {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {a n k r N : ℕ} {D : Bool}

theorem low_spot : Ext.spot j (endOf j z D) D ((0:ℕ):ℤ) = pt j z (endAddr j.s D) := by
  unfold Ext.spot endOf pt endAddr
  cases D <;> simp

/-- The root of an arm is a claim of the row. -/
theorem low_claim (h : Ext.rootAt j (endOf j z D) D a n) : claim j z (endAddr j.s D) (date a n) := by
  unfold Ext.rootAt at h
  rw [low_spot] at h
  exact h

theorem low_age : Ext.ageAt j (endOf j z D) D a 0 n = rowAge j z a (endAddr j.s D) n := by
  unfold Ext.ageAt
  rw [low_spot]
  rfl

/-- **A low arm cell needs a low root.** -/
theorem needs_root (A : armSites j z a N) (kQ : k ≤ j.s.Q) (rn : r+801*(j.s.Q*highN j.s) ≤ n) (nN : n ≤ N)
    (on : Ext.onAt j (endOf j z D) D a k n) (low : Ext.ageAt j (endOf j z D) D a k n ≤ growAt j.s-j.s.Q) :
    ∃ q, r ≤ q ∧ q ≤ n ∧ claim j z (endAddr j.s D) (date a q) ∧ rowAge j z a (endAddr j.s D) q ≤ growAt j.s := by
  by_contra! no
  have F := (A D 0 (Nat.zero_le _)).fund
  have rm := Ext.room F
  have gs : growAt j.s ≤ stopAt j.s := Nat.sub_le _ _
  have gp := grow_place F
  have two := (stages j.s).1
  have sw : stopAt j.s = j.s.U-10200000000*j.s.Q := rfl
  have kk : k*(801*highN j.s) ≤ 801*(j.s.Q*highN j.s) := by
    have := Nat.mul_le_mul_right (801*highN j.s) kQ
    have e : j.s.Q*(801*highN j.s) = 801*(j.s.Q*highN j.s) := by ring
    omega
  have key := Ext.lagging (r := r) (g := growAt j.s) (N := n) (fun k kQ => site_trunc (A D k kQ) nN)
    (fun q q1 q2 h => by rw [low_age]; exact no q q1 q2 (low_claim h)) gs (by omega) k n le_rfl (by omega) on
  omega

end any

variable (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {z : ℤ} {lo : Time} {a N n k : ℕ} {D : Bool}

end
end Gacs.Paper.SteadyBirth
