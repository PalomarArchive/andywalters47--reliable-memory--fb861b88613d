module

public import Race.Siege

/-! §§14.12, 14.16, 21.11. One step of a run. The newborn wants the next cell, in the
same direction, with the whole price of the remaining run still in hand. The reserve is
the moving one: 23 ages for every cell which the arm may still take in this stage. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {s : Level}

/-- What a tip still owes for its run, in tenths of an age. -/
def owed (x : Sprout s) := 230*(x.size.val-1-(centerDist x.toCell).toNat)

/-- The tip has time for all the cells its arm may still take. -/
def funded (x : Sprout s) : Prop :=
  10*x.age.val + (s.plan.R+230)*x.size.val + owed x < 10*x.stageEnd.val

/-- The tip stands on the side q of its center, or at the center facing q. -/
def facing (x : Sprout s) (q : Bool) : Prop := q = x.dir ∧ q = outwardAttempt x

theorem dist_toNat (x : Cell s) : ((centerDist x).toNat:ℤ) = |x.addr.val-center s| :=
  Int.toNat_of_nonneg (abs_nonneg _)

variable {p : Design} {δ : ℝ} {j : Stage p δ} {y : ℤ} {u v : Time} {r : Bool} {L : ℕ}

/-- The next cell outward is one farther from the center. -/
theorem outward_dist {d k : Sprout s} (turn : facing d (!r))
    (pos : d.addr.val = k.addr.val + sign r) :
    (centerDist k.toCell).toNat = (centerDist d.toCell).toNat + 1 ∧
      (!r) = decide (center s ≤ k.addr.val) ∧ (!r) = decide (center s < k.addr.val) := by
  have a := dist_toNat d.toCell
  have b := dist_toNat k.toCell
  change _ = |d.addr.val-center s| at a
  change _ = |k.addr.val-center s| at b
  obtain ⟨t,o⟩ := turn
  unfold outwardAttempt Fourteen.attempt at o
  by_cases mid : d.addr.val = center s
  · rw [mid,sub_self,abs_zero] at a
    cases r <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true,Bool.not_true,Bool.not_false] at pos ⊢
    · rw [abs_of_pos (by omega)] at b
      exact ⟨by omega,(decide_eq_true (by omega)).symm,(decide_eq_true (by omega)).symm⟩
    · rw [abs_of_neg (by omega)] at b
      exact ⟨by omega,(decide_eq_false (by omega)).symm,(decide_eq_false (by omega)).symm⟩
  rw [ite_eq_right mid] at o
  cases r <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true,Bool.not_true,Bool.not_false] at pos o ⊢
  · have o := of_decide_eq_true o.symm
    rw [abs_of_pos (by omega)] at a b
    exact ⟨by omega,(decide_eq_true (by omega)).symm,(decide_eq_true (by omega)).symm⟩
  · have o := of_decide_eq_false o.symm
    rw [abs_of_neg (by omega)] at a b
    exact ⟨by omega,(decide_eq_false (by omega)).symm,(decide_eq_false (by omega)).symm⟩

/-- The newborn wants the next cell with a price that is one cell smaller. -/
theorem Taking.relays (h : Taking j y r L u v)
    (paid : funded ((sight j y u).side r).2.sprout)
    (turn : facing ((sight j y u).side r).2.sprout (!r))
    (early : ((sight j y u).side r).2.sprout.age.val < Gap15.stopAt j.s)
    (more : (centerDist ((sight j y u).side r).2.sprout.toCell).toNat + 1 <
      ((sight j y u).side r).2.sprout.size.val)
    (inside : germEnd j.s false < (j.data y v).sprout.addr.val ∧
      (j.data y v).sprout.addr.val < germEnd j.s true)
    (last : (j.data y v).sprout.ends (!r) = (j.data y v).sprout.addr)
    (due : 20*((sight j y u).side r).2.sprout.stageStart.val + 3*(j.s.plan.R*((sight j y u).side r).2.sprout.size.val) ≤
      20*((sight j y u).side r).2.sprout.age.val) :
    let k := (j.data y v).sprout
    germWants k (!r) ∧ facing k (!r) ∧ k.dominant = true ∧ L ≤ k.size.val ∧
      10*k.age.val + (j.s.plan.R+230)*k.size.val + owed k + 230 < 10*k.stageEnd.val := by
  obtain ⟨germ,pos,age,size,lo,hi,dom,_,dir⟩ := h.born
  have grown := h.held.grows
  obtain ⟨dist,way,out⟩ := outward_dist turn pos
  let k := (j.data y v).sprout
  let d := ((sight j y u).side r).2.sprout
  change k.age.val = d.age.val at age
  change k.size.val = d.size.val at size
  change k.stageStart.val = d.stageStart.val at lo
  change k.stageEnd.val = d.stageEnd.val at hi
  change (centerDist d.toCell).toNat + 1 < d.size.val at more
  change (centerDist k.toCell).toNat = (centerDist d.toCell).toNat + 1 at dist
  change 10*d.age.val + (j.s.plan.R+230)*d.size.val + 230*(d.size.val-1-(centerDist d.toCell).toNat) <
    10*d.stageEnd.val at paid
  have face : facing k (!r) := by
    refine ⟨way.trans dir.symm,?_⟩
    unfold outwardAttempt Fourteen.attempt
    by_cases mid : k.addr.val = center j.s
    · rw [ite_eq_left mid]; exact way.trans dir.symm
    · rw [ite_eq_right mid]; exact out
  have price : 10*k.age.val + (j.s.plan.R+230)*k.size.val + owed k + 230 < 10*k.stageEnd.val := by
    unfold owed
    rw [age,size,hi,dist]
    omega
  refine ⟨⟨germ,?_,?_,?_,inside.1,inside.2,face.1,face.2,?_,last,?_⟩,face,dom.trans h.held.winning,
    h.held.large.trans_eq size.symm,price⟩
  · change d.stageStart.val + j.s.plan.R*d.size.val/10 ≤ d.age.val ∧ d.age.val < d.stageEnd.val at grown
    change k.stageStart.val + j.s.plan.R*k.size.val/10 ≤ k.age.val ∧ k.age.val < k.stageEnd.val
    rw [lo,size,age,hi]; exact grown
  · rw [Nat.add_mul] at price
    change 10*k.age.val + j.s.plan.R*k.size.val < 10*k.stageEnd.val + shiftCost k
    omega
  · rw [show (j.data y v).sprout.age.val = d.age.val from age]; exact early
  · have b := dist_toNat k.toCell
    change |k.addr.val-center j.s| < (k.size.val:ℤ)
    rw [←b,dist,size]
    exact_mod_cast more
  · change 20*k.stageStart.val + 3*(j.s.plan.R*k.size.val) ≤ 20*k.age.val
    rw [lo,size,age]; exact due

/-- The debt covers one cell which costs at most 23 ages. -/
theorem funded.later {x z : Sprout s} (h : 10*x.age.val + (s.plan.R+230)*x.size.val + owed x + 230 < 10*x.stageEnd.val)
    (size : z.size = x.size) (addr : z.addr = x.addr) (stop : z.stageEnd = x.stageEnd)
    (pace : z.age.val ≤ x.age.val+23) : funded z := by
  have o : owed z = owed x := by
    unfold owed centerDist
    rw [size]
    rw [addr]
  unfold funded
  rw [o,size,stop]
  omega

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Taking.relays
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.funded.later
