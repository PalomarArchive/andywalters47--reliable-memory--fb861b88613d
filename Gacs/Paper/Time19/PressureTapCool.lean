module

public import Gacs.Paper.Time19.PressureStageSpan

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

def cooling (a last : ℕ) (d : D s) :=
  d.kind = .germ ∧ (d.core.val.age.val < last →
    d.core.val.stageStart.val = a ∧ d.core.val.stageEnd.val = last ∧
    a ≤ d.core.val.age.val ∧ (d.core.val.age.val = a → 1 ≤ d.marchWait.val ∧ d.marchWait.val ≤ 128))

theorem coolWait (v : Input (Cell s)) (w : Counter p₁) (lo : 1 ≤ w.val) (hi : w.val ≤ 129)
    (stay : (march v w).1.age = v.center.age) :
    1 ≤ (Seventeen.resumed v w).val ∧ (Seventeen.resumed v w).val ≤ 128 := by
  have no : w.val = 1 → ¬mayMarch v := by
    intro one ok
    have advance : (march v w).1 = plus v.center := by simp [march,(fires _).mpr one,ok]
    rw [advance] at stay
    exact (Nat.ne_of_lt (Nat.lt_succ_self _))
      ((congrArg Fin.val stay.symm).trans (plus_age ok.2.1).1)
  have mid : Seventeen.pause = 65 := rfl
  have one : w.val ≠ 0 := by omega
  simp only [Seventeen.resumed,march,waitStep,one,Bool.not_true,Bool.false_or,decide_eq_true_eq,
    ite_false,Seventeen.halfway]
  split_ifs <;> simp only [loaded] <;> grind

theorem cooling.step {a last : ℕ} (h : cooling a last i.center.2) (act : Follows i d)
    (on : d.kind = .germ) (young : i.center.2.core.val.age.val < s.U-2) : cooling a last d := by
  have age := (readout act h.1 on).2.1
  have lo := advances (i:=i) h.1
  rw [←age] at lo
  refine ⟨on,fun early => ?_⟩
  obtain ⟨first,stop,old,next⟩ := h.2 (lo.trans_lt early)
  have same : stageUpdate i.center.2.core.val = i.center.2.core.val :=
    ite_eq_right (fun z => by have eq := z.2;omega)
  obtain ⟨_,start,finish⟩ := captured act h.1 on
  rw [same] at start finish
  refine ⟨(congrArg Fin.val start).trans first,(congrArg Fin.val finish).trans stop,old.trans lo,?_⟩
  intro here
  obtain ⟨bound,small⟩ := next (by omega)
  obtain ⟨m,w⟩ := marchData act h.1 on
  rw [w,marchRegular (i:=i) h.1 (.inl young)]
  exact coolWait _ _ bound (by omega) (m.symm.trans (show d.core.val.age = i.center.2.core.val.age from Fin.ext (by omega)))

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
