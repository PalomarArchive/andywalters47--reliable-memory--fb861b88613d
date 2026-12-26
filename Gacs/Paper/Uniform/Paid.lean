module

public import Gacs.Paper.Uniform.Description
public import Gacs.Paper.Uniform.Executable

/-! I → F. For fixed syntax, scalar utility allowance and
field count, one lower bound on R pays space and all three
§19.7 evaluations simultaneously at every level. This covers
the actual interpreter, including its self text and arithmetic.
The wide distributed transfers and coding are separate. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Fabric
open Twelve Eleven Frontier
open Nine (Params Rules text workSpace workTime)
noncomputable section

def spaceFee (P : Rules) (A h : ℕ) :=
  coefficient P (multiplier A h) * (textRate P A h + multiplier A h) + 1

def timeFee (P : Rules) (A h : ℕ) :=
  3 * coefficient P (multiplier A h) * (textRate P A h)^2 * multiplier A h

/-- This number is computed from the fixed program and two
fixed width allowances. It uses no level, period or radius. -/
def threshold (P : Rules) (A h : ℕ) :=
  max (3 * multiplier A h) (max (spaceFee P A h) (timeFee P A h) * 64000)

variable (P : Rules) (A : ℕ) (s : Level) (a : Upper.Sizes)

def bill := allocation P (Template.more s a) (multiplier A s.plan.h) (Upper.total s a)

private theorem space_price (e : affordable A s a.utility) :
    (bill P A s a).space+1 ≤ spaceFee P A s.plan.h * (basis s+1)^3 := by
  let n := (text P (Template.settings s a)).length
  let q := Upper.total s a
  let h := multiplier A s.plan.h
  have x : n+1 ≤ textRate P A s.plan.h * (basis s+1) := text_paid P s a A e
  have y : q ≤ h*(basis s+1) := linear s a A e
  have z := Uniform.space_price P n q h
  apply le_trans (Nat.add_le_add_right z 1)
  rw [workSpace]
  calc
    _ ≤ coefficient P h * ((textRate P A s.plan.h+h)*(basis s+1)) + 1 := by
      rw [add_mul]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
    _ ≤ spaceFee P A s.plan.h * (basis s+1) := by
      unfold spaceFee h
      rw [Nat.succ_mul,← mul_assoc]
      omega
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)

private theorem time_price (e : affordable A s a.utility) :
    3*(bill P A s a).time ≤ timeFee P A s.plan.h * (basis s+1)^3 := by
  let n := (text P (Template.settings s a)).length
  let q := Upper.total s a
  let h := multiplier A s.plan.h
  have x : n+1 ≤ textRate P A s.plan.h * (basis s+1) := text_paid P s a A e
  have y : q ≤ h*(basis s+1) := linear s a A e
  change 3*(coefficient P h * (n+1)^2 * q) ≤ _
  apply le_trans (Nat.mul_le_mul_left 3 (Nat.mul_le_mul
      (Nat.mul_le_mul_left (coefficient P h) (Nat.pow_le_pow_left x 2)) y))
  unfold timeFee h
  exact le_of_eq (by ring)

theorem paid (e : affordable A s a.utility) (f : funded s.plan)
    (r : threshold P A s.plan.h ≤ s.plan.R) :
    (bill P A s a).space+1 ≤ s.Q ∧ 3*(bill P A s a).time ≤ s.Q := by
  have b := (max_le_iff.mp r).2
  have c := all_levels s f _ b
  exact ⟨(space_price P A s a e).trans
    ((Nat.mul_le_mul_right _ (le_max_left _ _)).trans c),
    (time_price P A s a e).trans
    ((Nat.mul_le_mul_right _ (le_max_right _ _)).trans c)⟩

theorem available : s.Q ≤ s.compute := by
  have k := s.plan.positive
  have t := (lengths s.plan s.n).2.1
  have b : 0 < s.next.P := (lengths s.plan (s.n+1)).2.2.1
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos k t) b)

end
end Gacs.Paper.Uniform.Fabric
