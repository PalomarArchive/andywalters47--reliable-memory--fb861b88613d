module

public import Gacs.Paper.Uniform.LiveRecoverPack

/-! §19.1. Commit one simultaneous expression to a selected bank of all field columns. The stack is internal and the destination may also be an argument of the expression. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Tree
open Gacs.Strong (Word)
open Twelve RS Parity
variable {d n t k m i j : ℕ}
set_option synthInstance.maxSize 1024

variable {g N : ℕ} {x : Trace} {u : Expr} {a b : Register}

def widthOf (d n : ℕ) := n * RS.width d
def slot (d n : ℕ) (x : Trace) (t : ℕ) (k : Register) : Fin n → Wire.Row d :=
  fun i => sheet d (window x (RS.width d*i.val)) t k.val

def localBank (d : ℕ) (x : Trace) (t g : ℕ) :=
  bank d (window x (RS.width d*g)) t

def applyTo (w : ℕ) (a : Register) (u : Expr) : Job :=
  thenJob ((u.emit 112).length*Parity.charge w) (columns w (u.emit 112))
    (Parity.place 112 a.val)

def lengthOf (w : ℕ) (u : Expr) := (u.steps+1)*Parity.charge w

abbrev RunsOn (d n : ℕ) (x : Trace) (t : ℕ) (a : Register) (u : Expr) :=
  Plays (widthOf d n) x t (lengthOf (RS.width d) u) (applyTo (RS.width d) a u)

theorem bounds (i : Fin n) (d : ℕ) :
    RS.width d*i.val+RS.width d ≤ widthOf d n := by
  rw [← Nat.mul_succ,Nat.mul_comm,widthOf]
  exact Nat.mul_le_mul_right _ i.isLt

theorem Registers (p : RunsOn d n x t a u) (i : Fin n) :
    Performs d i.val (window x (RS.width d*i.val)) t (u.emit 112) ∧
    sheet d (window x (RS.width d*i.val)) (t+lengthOf (RS.width d) u) a.val =
      sheet d (window x (RS.width d*i.val)) (cutOff d 112 t u) 112 ∧
    ∀ b : Register, b ≠ a →
      slot d n x (t+lengthOf (RS.width d) u) b i = slot d n x t b i := by
  have bill : lengthOf (RS.width d) u =
      (u.emit 112).length*Parity.charge (RS.width d)+Parity.charge (RS.width d) := by
    rw [Expr.charge,lengthOf,Nat.succ_mul]
  rw [RunsOn,bill,applyTo] at p
  obtain ⟨first,last⟩ := split_run p
  have v := onStripe first (bounds i _)
  have hold (j : ℕ) (free : j < Slot.boxes) (neq : j ≠ a.val) :
      ∀ h ≤ Parity.charge (RS.width d), ∀ y < widthOf d n,
      x (cutOff d 112 t u+h) y j = x (cutOff d 112 t u) y j :=
    fun _ l _ e => Plays.unchanged (fun z e' => last z (e'.trans_le l)) free e
      (fun _ _ => other _ neq)
  refine ⟨v,?_,fun b diff => ?_⟩
  · rw [bill,← Nat.add_assoc]
    funext y
    have hi := bounds i d
    have f : RS.width d*i.val+y.val < widthOf d n := by omega
    obtain ⟨z,l⟩ := Nat.exists_eq_succ_of_ne_zero (charged (RS.width d)).ne'
    have e := last z (by omega) _ f a.val a.kept.1.2
    rw [Parity.place,written] at e
    change x (cutOff d 112 t u + Parity.charge (RS.width d)) (RS.width d*i.val+y.val) a.val = _
    rw [l]
    exact e.trans (hold 112 (by decide) (by have := a.small;omega) z (by omega) _ f)
  · rw [bill,← Nat.add_assoc,slot,slot,← constant_before v b.small b.kept]
    funext y
    have := bounds i d
    exact hold b.val b.kept.1.2 (fun e => diff (Subtype.ext e)) _ le_rfl _ (by omega)

theorem executed (p : RunsOn d n x t a u) (h : u.height ≤ 16) (i : Fin n) :
    slot d n x (t+lengthOf (RS.width d) u) a i = u.eval i.val (localBank d x t i.val) :=
  (Registers p i).2.1.trans (computed (Registers p i).1 le_rfl (by unfold Slot.boxes;omega))

theorem kept (p : RunsOn d n x t a u) (diff : b ≠ a) :
    slot d n x (t+lengthOf (RS.width d) u) b = slot d n x t b :=
  funext fun i => (Registers p i).2.2 b diff

end Gacs.Paper.Uniform.Live.Recover.Tree

