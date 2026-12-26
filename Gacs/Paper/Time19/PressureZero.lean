module

public import Gacs.Paper.Time19.PressureClearGoal
public import Gacs.Paper.S17.DoomStone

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

variable {s : Level} {i : Input (Control.S s)} {d : D s} {r : Bool}

theorem cleanJump {x y : Cell s} (zero : x.age.val = 0) (small : y.age.val < s.compute)
    (far : centerDist x ≤ centerDist y) : Seventeen.jump false x y ≤ 0 := by
  have twin : s.compute + s.compute = s.process := rfl
  have u := (stages s).2.2.2
  have old : represents x 0 := by simp [represents,zero]
  have new : represents y y.age.val := by simp [represents]
  have h := Seventeen.jump_lift (k:=false) old new (by omega) (by omega)
  rw [h]
  simp only [Seventeen.potential,Seventeen.signed,Bool.false_eq_true,ite_false,Seventeen.height]
  omega

theorem netOut (u : Input (Marked s)) (m : Bool → Depth)
    (sample : ∀ j, u.adjacent j = true → Matched u.center.toCell (u.side j).toCell j →
      (u.side j).toCell.age.val < s.compute)
    (move : Seventeen.moves u m) (zero : u.center.toCell.age.val = 0) :
    u.center.raise = true := by
  obtain ⟨r,_,_,_,neighbors,_,rear,front,_⟩ := move
  by_contra! bad
  have wrong := Bool.eq_false_iff.mpr bad
  rw [wrong] at rear front
  have positive (v : Bool) : 0 < Seventeen.jump false u.center.toCell (u.side v).toCell := by
    by_cases h : v = r
    · exact h ▸ front
    have h' : v = (!r) := by cases r <;> cases v <;> simp at h ⊢
    rw [h',rear]
    decide
  have both (v : Bool) : centerDist (u.side v).toCell < centerDist u.center.toCell := by
    by_contra! h
    obtain ⟨a,b⟩ := neighbors v
    exact (positive v).not_ge (cleanJump zero (sample v a b) h)
  have l := both false
  have r' := both true
  rw [centerDist,centerDist,(neighbors false).2.next] at l
  rw [centerDist,centerDist,(neighbors true).2.next] at r'
  simp [abs_eq_max_neg,sign] at l r'
  omega

theorem ageSmall (center : (cells i).center.age.val < s.compute)
    (sample : ∀ j, i.adjacent j = true → Matched (cells i).center ((cells i).side j) j →
      ((cells i).side j).age.val < s.compute) :
    (ageOut i).val ≤ (cells i).center.age.val + 1 := by
  have bound : (cells i).center.age.val+1 < s.U := by
    have := (stages s).2.2
    omega
  by_cases pos : 0 < (cells i).center.age.val
  · exact (Seventeen.one_adjust i pos bound).1
  have zero := Nat.eq_zero_of_not_pos pos
  unfold ageOut
  split
  · unfold rephase
    split
    · rename_i m
      split
      · have h : i.center.2.raise = true := netOut (pulseRead i) _ sample m zero
        have nz : NeZero s.U := ⟨by omega⟩
        rw [h]
        simp [adjust,sign,zero,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt
          (show 1 < s.U by omega)]
      exact Nat.le_succ _
    exact Nat.le_succ _
  simp only [movement,marchStep]
  split
  · rename_i p
    exact (Thirteen.plus_age (x:=(cells i).center) p.2.2.1).1.le
  exact Nat.le_succ _
end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
