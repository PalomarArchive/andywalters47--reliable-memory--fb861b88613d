module

public import Gacs.Paper.Time19.PressureLowCounter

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

theorem lowWait (v : Input (Cell s)) (w : Counter p₁)
    (little : (Seventeen.resumed v w).val ≤ 12) :
    mayMarch v ∧ w.val = (Seventeen.resumed v w).val + 1 ∧ (march v w).1 = v.center := by
  have openNow : mayMarch v := by
    by_contra no
    have hi : Seventeen.pause ≤ (Seventeen.resumed v w).val := (Seventeen.bypass _ w no).2
    exact (by decide : ¬Seventeen.pause ≤ 12) (hi.trans little)
  have unpaid : (march v w).1 = v.center := by
    by_contra moved
    rw [Seventeen.spaced _ _ moved] at little
    exact (by decide : ¬(loaded p₁).val ≤ 12) little
  refine ⟨openNow,?_,unpaid⟩
  simp only [Seventeen.resumed,openNow,not_true_eq_false,and_false,ite_false,march,waitStep,
    Bool.not_true,Bool.false_or,decide_eq_true_eq] at little ⊢
  split_ifs at little ⊢ <;> simp only [loaded] at little ⊢ <;> have : p₁ = 132 := rfl <;> omega

theorem marchOld (act : Follows i d) (prev : i.center.2.kind ≠ .vac)
    (on : d.kind = .germ) (little : d.marchWait.val ≤ 12)
    (young : d.core.val.age.val < s.U-2) :
    i.center.2.kind = .germ ∧ mayMarch (cells i) ∧ i.center.2.marchWait.val = d.marchWait.val+1 ∧
      i.center.2.core.val.age = d.core.val.age := by
  have was := lowOld act prev on (.inl little)
  obtain ⟨state,meter⟩ := marchData act was on
  have bound := advances (i:=i) was
  rw [←(readout act was on).2.1] at bound
  rw [meter,marchRegular was (.inl (bound.trans_lt young))] at little ⊢
  obtain ⟨yes,eq,m⟩ := lowWait _ _ little
  rw [m] at state
  exact ⟨was,yes,eq,state.symm⟩

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
