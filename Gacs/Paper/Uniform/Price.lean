module

public import Gacs.Paper.Uniform.Interpret
public import Gacs.Paper.Uniform.TextWall

/-! I → §9.2. The exact charged runtime on a tape with m
interior sites is bounded by a fixed multiple of m².
For a fixed template, the Rule Language price then holds
whenever the narrow input width is bounded by W times the
square of the description length. No payload is on this tape. -/

@[expose] public section

namespace Gacs.Paper.Uniform
open Nine Reader
noncomputable section
variable {m q n W : ℕ}

private theorem list_bound {α : Type} (s : List α) (u v : α → ℕ)
    (e : ∀ a, u a ≤ m*v a) :
    (s.map u).sum ≤ m*(s.map v).sum := by
  induction s with
  | nil => simp
  | cons a s ih => simp only [List.map_cons,List.sum_cons,mul_add]; exact Nat.add_le_add (e a) ih

private theorem overhead (x : ℕ) (e : 1 ≤ m) : x ≤ m*x := Nat.le_mul_of_pos_left x e

theorem comparisons_bound (s : List Inequality) (e : 1 ≤ m) :
    comparisons m s ≤ m*comparisons 1 s := by
  unfold comparisons
  rw [mul_add]
  refine Nat.add_le_add (list_bound _ _ _ (fun a => ?_)) (overhead 4 e)
  simp only [guardCost]
  have h := overhead a.1.length e
  nlinarith

theorem line_bound (I : Instruction) (e : 1 ≤ m) : lineCost m I + 5 ≤ m*(lineCost 1 I+5) := by
  have t := comparisons_bound I.tests e
  have l := overhead I.args.length e
  have r := overhead (body I.op).length e
  unfold lineCost calcCost argCost Reader.action
  nlinarith

def rate (P : Rules) := 110 + lines 1 P

theorem rounds_bound (P : Rules) (e : 1 ≤ m) : rounds P m+1 ≤ rate P * m := by
  have z : lines m P ≤ m*lines 1 P := by
    unfold lines; rw [mul_add]
    exact Nat.add_le_add (list_bound _ _ _ (fun i => line_bound i e)) (overhead _ e)
  unfold rounds rate
  nlinarith

theorem step_bound (P : Rules) (e : 1 ≤ m) : steps P m ≤ (2*rate P+1)*m^2 := by
  unfold steps
  have v := Nat.mul_le_mul_right m (rounds_bound P e)
  nlinarith

/-- The rule text fixes one worst-case temporary precision.
This includes the full intermediate numerators used in division.
Pay by the text length N that is actually stored by My-rules. -/
def factor (P : Rules) := 2*(rules.write P).length + 1
def lengthBound (P : Rules) (n q : ℕ) :=
  factor P * ((Process.startText P).length+n+3*q)

theorem base_length (P : Rules) (n q : ℕ) :
    (Process.startText P).length+n+3*q ≤ lengthBound P n q :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem expression_space {P : Rules} {I : Instruction} (i : I ∈ P)
    (F : Params) (q : ℕ) (h : 0 < q) :
    2*(reserve I.op * budget F q)+1 ≤ lengthBound P (text P F).length q := by
  have w : reserve I.op ≤ (P.map fun J => reserve J.op).sum := by
    induction P with
    | nil => contradiction
    | cons a P ih =>
      rw [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp i with u|u
      · subst a; omega
      specialize ih u; omega
  have t := Nat.add_le_add_right (Nat.mul_le_mul_left 2 (w.trans (precision_paid P))) 1
  have k : budget F q ≤ (Process.startText P).length+(text P F).length+3*q := by
    rw [text_length]; unfold budget Process.directory; omega
  refine le_trans ?_ (Nat.mul_le_mul t k)
  rw [add_mul,one_mul,mul_assoc]
  unfold budget; omega

def coefficient (P : Rules) (W : ℕ) :=
  factor P*((Process.startText P).length+3) +
    ((2*rate P+1)*(factor P)^2)*(2*((Process.startText P).length+1)^2 + 18*W)

theorem space_price (P : Rules) (n q W : ℕ) :
    lengthBound P n q + 1 ≤ workSpace (coefficient P W) n q := by
  have h : factor P*((Process.startText P).length+3) ≤ coefficient P W := Nat.le_add_right _ _
  unfold workSpace
  apply le_trans _ (Nat.mul_le_mul_right _ h)
  rw [mul_assoc]
  apply le_trans _ (Nat.mul_le_mul_left (factor P)
    (show (Process.startText P).length+n+3*q+1 ≤ ((Process.startText P).length+3)*(n+q+1) by
      nlinarith))
  rw [mul_add,mul_one]
  exact Nat.add_le_add_left (Nat.succ_pos _) _

private theorem length_square (u n q W : ℕ) (pos : 0 < q) (h : q ≤ W*(n+1)^2) :
    (u+n+3*q)^2 ≤ (2*(u+1)^2+18*W)*(n+1)^2*q := by
  have f : u+n ≤ (u+1)*(n+1) := by nlinarith
  have d := Nat.pow_le_pow_left f 2
  have a := Nat.mul_le_mul_left ((u+1)^2*(n+1)^2) (show 1 ≤ q from pos)
  have b := Nat.mul_le_mul_right q h
  have k := sq_nonneg ((u:ℤ)+n-3*q)
  have k' : (u+n+3*q)^2 ≤ 2*(u+n)^2+18*q^2 := by
    zify
    nlinarith
  apply le_trans k'
  nlinarith

/-- One coefficient works for every level and neighborhood.
q is the scalar input width after the packet split, not the
number of bits in the entire simulated state. -/
theorem time_price (P : Rules) (pos : 0 < q) (h : q ≤ W*(n+1)^2) :
    steps P (lengthBound P n q) ≤ workTime (coefficient P W) n q := by
  have e : 1 ≤ lengthBound P n q := (show 1 ≤ _ by omega).trans (base_length P n q)
  apply le_trans (step_bound P e)
  have l := length_square (Process.startText P).length n q W pos h
  rw [lengthBound,mul_pow,← mul_assoc]
  apply le_trans (Nat.mul_le_mul_left ((2*rate P+1)*(factor P)^2) l)
  unfold coefficient workTime
  rw [← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

end
end Gacs.Paper.Uniform
