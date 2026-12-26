module

public import Gacs.Paper.Time19.PressureShort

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

theorem hasRoot (j : Stage p δ) (place : near p.plan j.n x y) (i : Address j.s) :
    ∃ c, y = body j c i.val ∧ anchored j x c := by
  let c := y - (i.val-center j.s)*j.s.B
  refine ⟨c,by unfold body c;ring,?_⟩
  intro z
  have B : big p.plan j.n = (j.s.Q:ℤ)*j.s.B := by
    exact_mod_cast (limits j.s).1
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have q : (0:ℤ) < j.s.Q := by
    have v : 0 < j.s.Q := lt_of_lt_of_le (by decide) (stages j.s).1
    exact_mod_cast v
  have eq : body j c z.val = y + (z.val - i.val)*j.s.B := by unfold body c;ring
  have bound : |(z.val-i.val)*j.s.B| ≤ 5*big p.plan j.n := by
    rw [abs_mul,abs_of_pos pos,B,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ pos.le
    have a := i.property
    have b := z.property
    rw [Set.mem_Ico] at a b
    rw [abs_le]
    omega
  rw [abs_le] at bound
  have bigPos : 0 < big p.plan j.n := B.symm ▸ mul_pos q pos
  unfold near at place
  rw [inner,eq]
  omega

theorem beforeCompute : BeforeCompute := by
  intro g e init room y place t early live
  obtain ⟨c,eq,root⟩ := hasRoot e.j place (e.j.data y t).core.val.addr
  have young := recentRoot _ _ e.j e.x c (e.j.data y t).core.val.addr t init e.waiting.1 root
    ((early.trans e.time).trans le_self_add) (by rw [col,←eq];exact live) (by rw [col,←eq])
  rw [col,←eq] at young
  have clock := (young.trans (mul_le_mul_of_nonneg_left early zero_le)).trans_lt (earlyStop g e init room)
  exact Nat.cast_lt.mp (lt_of_mul_lt_mul_right clock zero_le)

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
