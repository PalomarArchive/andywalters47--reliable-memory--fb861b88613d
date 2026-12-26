module

public import Gacs.Paper.Gap15.ClockCharge
public import Gacs.Paper.Control.Ancestry

/-! G · §16.4 → §20.2. A surviving cell either pays at most one backward age, or crosses the actual last-to-first boundary. Include a frozen correction at either endpoint. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}


open Control (ageOut cells rephase movement marchStep)

def wraps (x y : Age s) := x.val = s.U-1 ∧ y.val = 0

theorem adjust_loss (x : Age s) (b : Bool) :
    x.val ≤ (adjust x (sign b)).val+1 ∨ wraps x (adjust x (sign b)) := by
  have bound := x.isLt
  have : NeZero s.U := ⟨by omega⟩
  cases b with
  | false =>
    by_cases left : 0 < x.val
    · have eq : (x.val:ZMod s.U) + ((-1:ℤ).sign:ZMod s.U) = ((x.val-1:ℕ):ZMod s.U) := by
        rw [Nat.cast_sub left,Nat.cast_one,show (-1:ℤ).sign = -1 by decide]
        simp [sub_eq_add_neg]
      left
      simp only [adjust,sign,Bool.false_eq_true,ite_false,eq,ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega : x.val-1 < s.U)]
      omega
    exact .inl (by omega)
  | true =>
    have eq : (x.val:ZMod s.U) + ((1:ℤ).sign:ZMod s.U) = ((x.val+1:ℕ):ZMod s.U) := by
      rw [Nat.cast_add,Nat.cast_one,show (1:ℤ).sign = 1 by decide]
      simp
    simp only [wraps,adjust,sign,ite_true,eq,ZMod.val_natCast]
    by_cases room : x.val+1 < s.U
    · rw [Nat.mod_eq_of_lt room];omega
    rw [show x.val+1 = s.U by omega,Nat.mod_self]
    omega

theorem age_loss (i : Ten.Input (Control.S s)) :
    (cells i).center.age.val ≤ (ageOut i).val+1 ∨ wraps (cells i).center.age (ageOut i) := by
  unfold ageOut
  split
  · unfold rephase
    split
    · split
      · exact adjust_loss _ _
      exact .inl (Nat.le_succ _)
    exact .inl (Nat.le_succ _)
  unfold movement marchStep
  dsimp only
  split
  · rename_i q
    rw [(plus_age q.2.2.1).1]
    exact .inl (by omega)
  exact .inl (Nat.le_succ _)

theorem loss_or_reset {i : Ten.Input (Control.S s)} {z : Control.D s}
    (act : Control.Follows i z) (live : i.center.2.kind.live) (out : z.kind.live) :
    wraps (cells i).center.age z.repair.age ∨
    ((cells i).center.kind = z.kind ∧ (cells i).center.addr = z.repair.addr ∧
       (cells i).center.age.val ≤ z.repair.age.val+1) := by
  have result := act.head out.1
  rcases (act.survivor live out).2 with ⟨_,g⟩|⟨f,_,g⟩
  · rw [g] at result
    have eq : z.repair.age = ageOut i := congrArg Head.age result
    rw [eq]
    exact (age_loss i).elim (fun loss =>
      .inr ⟨(congrArg Head.kind result).symm,(congrArg Head.addr result).symm,loss⟩) Or.inl
  rw [g] at result
  exact .inl ⟨f.1,congrArg Fin.val (congrArg Head.age result)⟩

end
end Gacs.Paper.Frontier
