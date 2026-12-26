module

public import Gacs.Paper.Uniform.LiveGeometry
public import Gacs.Paper.Uniform.LiveBoundsText
public import Gacs.Paper.Uniform.LiveBill

/-! I → 19.5. Budget the three actual argument copies in
the preparation quarter. A bit gets six times the occupied
prefix length. The three arguments together fit into Q
ages. This is a different quarter from Interpret. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk
open Nine Twelve Frontier Template
open scoped Classical
noncomputable section

def plan (f : ℕ) (t : Sample) : Geometry := ⟨arguments f t,stem f t.s,word f t.s⟩
def layout (v : Writer) (z : Sample) : Geometry :=
  ⟨1+(Boot.P v+Boot.N v)+(Process.directory z.F).length,z.trailer,z.q⟩

theorem actual (v : Writer) (f : ℕ) (t z : Sample)
    (s : t.s = z.bottom) (q : z.slots = slots f z.bottom)
    (n : Boot.stated t = Boot.N v) (p : Boot.prefixed t = Boot.P v) :
    plan f t = layout v z := by
  unfold plan layout arguments start Sample.F Sample.trailer Sample.q
  rw [s,q,n,p]
  rfl

theorem exact_size (v : Writer) (z : Sample) :
    (layout v z).reach = 1+((Process.startText (v.rules calls)).length +
      (text (v.rules calls) z.F).length)+3*z.q := by
  rw [text_length]
  change 1+(Boot.P v+Boot.N v)+(Process.directory z.F).length+3*z.q =
    1+(Boot.P v+(Boot.N v+(Process.directory z.F).length))+3*z.q
  omega

private theorem terms (P : Rules) (n q W : ℕ) (h : q ≤ W*(n+1)^2) :
    18*(1+((Process.startText P).length+n)+3*q) ≤ coefficient P W * (n+1)^2 := by
  let u := (Process.startText P).length
  have k : 1+(u+n) ≤ (u+1)^2*(n+1)^2 := by
    have a : 1+(u+n) ≤ (u+1)*(n+1) := by nlinarith
    rw [← mul_pow]
    exact a.trans (Nat.le_self_pow (by decide) _)
  have s : 18 ≤ (2*rate P+1)*(factor P)^2 := by
    have j : 18 ≤ 2*rate P + 1 := by unfold rate; omega
    exact j.trans (Nat.le_mul_of_pos_right _ (by unfold factor; positivity))
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.le_add_left _ _ :
    (2*rate P+1)*(factor P)^2*(2*(u+1)^2+18*W) ≤ coefficient P W))
  rw [mul_assoc]
  exact le_trans (Nat.mul_le_mul_left 18 (show 1+(u+n)+3*q ≤
    (2*(u+1)^2+18*W)*(n+1)^2 by
      rw [add_mul,mul_assoc,mul_assoc]
      omega)) (Nat.mul_le_mul_right _ s)

theorem fee (v : Writer) (z : Sample) (A : ℕ)
    (h : Fabric.affordable A z.bottom z.slots.utility) :
    (layout v z).duration ≤ (Eval.price v z A).time := by
  let P := v.rules calls
  let n := (text P z.F).length
  let W := Fabric.multiplier A z.bottom.plan.h
  have a := terms P n z.q W (Fabric.narrow P _ _ _ h)
  rw [Geometry.duration,Geometry.slot,exact_size]
  change 3*z.q*(6*(1+((Process.startText P).length+n)+3*z.q)) ≤ coefficient P W * (n+1)^2 * z.q
  exact (show 3*z.q*(6*(1+((Process.startText P).length+n)+3*z.q)) =
    18*(1+((Process.startText P).length+n)+3*z.q)*z.q by ring).le.trans (Nat.mul_le_mul_right _ a)

theorem budget (v : Writer) (z : Sample) (A : ℕ)
    (h : Fabric.affordable A z.bottom z.slots.utility)
    (f : Eleven.funded z.bottom.plan)
    (r : Fabric.threshold (v.rules calls) A z.bottom.plan.h ≤ z.bottom.plan.R) :
    (layout v z).duration ≤ z.bottom.Q := by
  have t : 3*(Eval.price v z A).time ≤ z.bottom.Q := (Fabric.paid _ _ _ _ h f r).2
  exact (fee v z A h).trans (by omega)

end
end Gacs.Paper.Uniform.Live.Desk
