module

public import Gacs.Paper.Uniform.LiveParityOperator

/-! §19.1. Decode the physical lane command on an
arbitrary clean tiled call and expose the actual next bit for
every individual work or output destination. -/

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

def board (v : Literal p m) (D : Seed s) (x : ℤ) : Layout.Pass (Seed.width s) :=
  fun bit t i k => if e : k < mailCount s then
    D.array v (x+i) t (mailAt ⟨k,e⟩) bit else false

def legal (i : ℕ) (r : Ref) := r.2 < Slot.boxes ∧ (r.1 = some false → 0 < i)

theorem realize_source (r : Ref) (l : legal i r) (room : Slot.boxes ≤ mailCount s)
    (bit : Fin (Seed.width s))
    (cl : Turn.rowAt D.paint (Turn.Powered.controls (D.line v t)) t) :
    realizes ((slots Access.fixed s).bus s) (D.pack v x t i) bit
      (source (board v D x bit t) i) r := by
  let m : Box s := ⟨r.2,l.1.trans_le room⟩
  refine ⟨(r.1,m),?_,?_⟩
  · have h : (Orders.small r.2 : Option (Box s)) = some m := dite_eq_left m.isLt
    change ((Orders.small r.2 : Option (Box s)) >>= fun y => some (r.1,y)) = _
    rw [h];rfl
  have g : Command.source (D.pack v x t i) (r.1,m) =
      atSide (D.pack v x t i) r.1 (mailAt m) := by
    rcases r with ⟨j,k⟩;cases j <;> rfl
  refine (congrFun g bit).trans ?_
  rw [Seed.array_at cl]
  have eq : fromAddr (x+i) r.1 = x+cell i r := by
    rcases r with ⟨j,k⟩
    cases j with
    | none => rfl
    | some j =>
      cases j
      · have a : 0 < i := l.2 rfl
        simp [cell,fromAddr,sign];omega
      simp [cell,fromAddr,sign];omega
  have gate : source (board v D x bit t) i r = board v D x bit t (cell i r) r.2 := by
    rcases r with ⟨j,k⟩
    cases j with
    | none => rfl
    | some j => cases j <;> rfl
  rw [eq,gate,board,dite_eq_left (l.1.trans_le room)]

theorem actual (b : Funded v (task y)) (clock :
    Turn.rowAt D.paint (Turn.Powered.controls (D.line v t)) t)
    (room : Slot.boxes ≤ mailCount s)
    (bit : Fin (Seed.width s)) (kb : k < Slot.boxes) (a : Act)
    (h : let o := (p.call (D.site v x t i).blur).effect.orders
         o.put = none ∧ o.move k = none ∧ o.action k = a)
    (l : inputs (legal i) a) :
    board v D x bit (t+1) i k =
      actBit (source (board v D x bit t) i) (board v D x bit t i k) a := by
  let H : Box s := ⟨k,kb.trans_le room⟩
  simp only [board,dite_eq_left (kb.trans_le room)]
  rw [Seed.next_mail clock x i b H]
  exact operator _ _ _ _ (source (board v D x bit t) i) _ H a h.1 h.2.1 h.2.2
    (lift l (fun r u => realize_source r u room bit clock))


end Pulse.BusRun

end
end Gacs.Paper.Uniform.Live.Parity

