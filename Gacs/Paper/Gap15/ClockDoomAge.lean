module

public import Gacs.Paper.Gap15.ClockDoomEdge

/-! G · §16.4 → §20.2. The real signed update cannot leave the old reserve through either modular boundary, provided the moving member has not reached the distinguished center. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

open Fifteen Gap15
namespace Doom


theorem bounded_adjust (a : Age s) (k : Bool)
    (past : s.U-2*s.Q < a.val)
    (left : k = false → s.U-2*s.Q+1 < a.val)
    (right : k = true → a.val+1 < s.U) :
    s.U-2*s.Q < (adjust a (sign k)).val := by
  have : NeZero s.U := ⟨by have := stages s;omega⟩
  cases k with
  | false =>
    have retreat := left rfl
    have eq : (a.val:ZMod s.U) + ((-1:ℤ).sign:ZMod s.U) = ((a.val-1:ℕ):ZMod s.U) := by
      rw [Nat.cast_sub (show 1 ≤ a.val by omega),Nat.cast_one,show (-1:ℤ).sign = -1 by decide]
      simp [sub_eq_add_neg]
    simp only [adjust,sign,Bool.false_eq_true,ite_false,eq,ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega : a.val-1 < s.U)]
    omega
  | true =>
    have eq : (a.val:ZMod s.U) + ((1:ℤ).sign:ZMod s.U) = ((a.val+1:ℕ):ZMod s.U) := by
      rw [Nat.cast_add,Nat.cast_one,show (1:ℤ).sign = 1 by decide]
      simp
    simp only [adjust,sign,ite_true,eq,ZMod.val_natCast,Nat.mod_eq_of_lt (right rfl)]
    omega


open Control
variable {i : Ten.Input (S s)} {z : D s}

def peers (i : Ten.Input (S s)) :=
  (cells i).center.frozen.val = 0 ∨
  ∀ r, i.adjacent r → Matched (cells i).center ((cells i).side r) r → late ((cells i).side r)

theorem aged (old : late (cells i).center)
    (safe : peers i) (off : (cells i).center.addr.val ≠ center s) :
    s.U-2*s.Q < (ageOut i).val := by
  rw [ageOut]
  split
  · rename_i pinned
    have all := safe.resolve_left pinned.2
    rw [rephase]
    split
    · rename_i g
      split
      · exact bounded_adjust _ _ old (outward g old all) (inward g old all off)
      exact old
    exact old
  unfold movement marchStep
  dsimp only
  split
  · rename_i g
    rw [(plus_age g.2.2.1).1]
    exact lt_trans old (Nat.lt_succ_self _)
  exact old

end Doom


end Stage

end
end Gacs.Paper.Frontier
