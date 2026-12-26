module

public import Gacs.Paper.Time19.PressureAges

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

variable {p : Design} {δ : ℝ} {j : Stage p δ} {x c y : ℤ} {a b t u v q : Time}
  {r : Bool} {i : Address j.s}

def between (j : Stage p δ) (x y : ℤ) := |y-x| ≤ 105*big p.plan j.n

def home (j : Stage p δ) (y : ℤ) (i : Address j.s) := y - (i.val-center j.s)*j.s.B

@[simp] theorem own (j : Stage p δ) (y : ℤ) (i : Address j.s) :
    body j (home j y i) i.val = y := by
  unfold home body;ring

theorem crossSize (j : Stage p δ) (y : ℤ) (i z : Address j.s) :
    |body j (home j y i) z.val - y| ≤ 5 * big p.plan j.n := by
  have B : big p.plan j.n = (j.s.Q:ℤ)*j.s.B := by
    exact_mod_cast (limits j.s).1
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have eq : body j (home j y i) z.val - y = (z.val - i.val)*j.s.B := by
    unfold body home;ring
  rw [eq,abs_mul,abs_of_pos pos,B,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ pos.le
  have a := i.property
  have b := z.property
  rw [Set.mem_Ico] at a b
  rw [abs_le]
  omega

theorem between.housed (h : between j x y) (i : Address j.s) :
    anchored j x (home j y i) := by
  intro z
  have a := abs_le.mp (crossSize j y i z)
  have b := abs_le.mp h
  unfold inner
  omega

theorem coreBelt (j : Stage p δ) (h : coreGuard p.plan j.n x y) (i z : Address j.s) :
    between j x (body j (home j y i) z.val) := by
  have a := abs_le.mp (crossSize j y i z)
  have b := abs_le.mp h
  rw [between,abs_le]
  omega
end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
