module

public import Gacs.Paper.Uniform.LiveParityPhysical

/-! §§19.1,19.7. The scalar subtracks are read from
their own registers and old ports. The circuit sees no wide
payload digit on this bank. This lemma also retains the actual
terminal ports during the preparation stages. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}

open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open scoped Classical Template.Eval
namespace Pulse.BusRun
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {D : Seed s}
    {x : ℤ} {z : ℕ} {y : Wave.Triple s}

def registers (v : Literal p m) (D : Seed s) (x : ℤ) : Trace :=
  fun t i => (D.memo v x t i).narrow

def pin (v : Literal p m) (D : Seed s) (x : ℤ) (t i : ℕ) (r : Ref) :=
  lines (atSide (D.oldInput v x t i) r.1) r.2

theorem seen_source (cl : Turn.rowAt D.paint (Turn.Powered.controls (D.line v t)) t)
    (r : Ref) (l : legal i r) :
    pin v D x t i r = source (registers v D x t) i r := by
  have h : Ribbon.stored r.2 = true := decide_eq_true (Or.inl l.1)
  rw [pin,lines,feed,ite_eq_left h]
  rcases r with ⟨j,k⟩
  cases j with
  | none => rfl
  | some j =>
    change (Access.side j (D.site v x t i).blur).old.narrow k = _
    rw [Seed.neighbor cl]
    cases j
    · have a : 0 < i := l.2 rfl
      rw [show (i:ℤ) + sign false = ((i-1:ℕ):ℤ) by simp [sign];omega];rfl
    rw [show (i:ℤ) + sign true = ((i+1:ℕ):ℤ) by simp [sign]];rfl

theorem terminal (b : Funded v (task y))
    (cl : Turn.rowAt D.paint (Turn.Powered.controls (D.line v t)) t)
    (kb : k < Slot.boxes) (o : Orders)
    (eq : (p.call (D.site v x t i).blur).effect.mail.narrow =
      weave (D.oldInput v x t i) o)
    (nil : o.put = none) (mov : o.move k = none) :
    registers v D x (t+1) i k =
      actBit (pin v D x t i) (registers v D x t i k) (o.action k) := by
  have h := (Seed.returned cl x i b).narrow k
    (by unfold Ribbon.count;unfold Slot.boxes at kb;omega)
  refine h.trans ?_
  rw [eq]
  have store : Ribbon.stored k = true := decide_eq_true (Or.inl kb)
  simp only [weave,store,Bool.not_true,Bool.false_eq_true,ite_false,nil,mov]
  rfl

theorem scalar (b : Funded v (task y))
    (cl : Turn.rowAt D.paint (Turn.Powered.controls (D.line v t)) t)
    (kb : k < Slot.boxes) (o : Orders)
    (eq : (p.call (D.site v x t i).blur).effect.mail.narrow =
      weave (D.oldInput v x t i) o)
    (nil : o.put = none) (mov : o.move k = none)
    (l : inputs (legal i) (o.action k)) :
    registers v D x (t+1) i k =
      actBit (source (registers v D x t) i) (registers v D x t i k) (o.action k) := by
  rw [terminal b cl kb o eq nil mov]
  by_cases e : o.action k = .keep
  · rw [e];rfl
  exact depends l e (seen_source cl) _ _


end Pulse.BusRun

end
end Gacs.Paper.Uniform.Live.Parity

