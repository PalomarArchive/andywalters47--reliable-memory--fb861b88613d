module

public import Gacs.Paper.Uniform.LiveSaved
public import Gacs.Paper.Uniform.LiveBinding

/-! I → F. A bounded number of destinations is expanded
as literal expressions. The payload count and both packet
indices retain their actual variable width. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Twelve Template Twenty
noncomputable section

namespace Emit
def move (t : Level) (o : Orders) (j : ℕ) :=
  Bus.putMove (s := t) (Orders.shift t (o.move j))

def gate (t : Level) (o : Orders) (j : ℕ) :=
  Bus.putGate ((Orders.gate t (o.action j)).getD .identity)

structure Rows (m d : ℕ) (o : Sample → Orders) where
  put : Form m d (fun x => Bus.putPair (s := x.bottom) (Orders.pick x.bottom (o x).put))
  get : Form m d (fun x => Bus.putPair (s := x.bottom) (Orders.pick x.bottom (o x).get))
  transfer : ∀ i : Fin m, Form m d (fun x => move x.bottom (o x) i.val)
  apply : ∀ i : Fin m, Form m d (fun x => gate x.bottom (o x) i.val)

theorem fields_eq {m n : ℕ} (h : m = n) (w : ℕ) (f : ℕ → ℕ) :
    Bus.packFields w (fun i : Fin m => f i.val) =
    Bus.packFields w (fun i : Fin n => f i.val) := by subst m; rfl

variable {m d : ℕ} {o : Sample → Orders}

def produce (u : Rows m (d+3) o) : Form m (d+6) (fun x => (o x).emit x.bottom) := by
  let a := (Names.copy m).widen (e := d+3) (by omega)
  let moves := Form.fields (w := fun x => Bus.moveBits x.bottom)
    ((Names.move m).widen (by omega)) m (fun x i => move x.bottom (o x) i.val) u.transfer
  let gates := Form.fields (w := fun x => Bus.gateBits x.bottom)
    ((Names.gate m).widen (by omega)) m (fun x i => gate x.bottom (o x) i.val) u.apply
  let high := Form.cons moves (((Names.move m).power m).widen (by omega))
    (gates.widen (by omega : d+4 ≤ d+5))
  let get := Form.cons (u.get.widen (by omega : d+3 ≤ d+4)) (a.widen (by omega)) high
  let put := Form.cons (u.put.widen (by omega : d+3 ≤ d+4)) (a.widen (by omega)) get
  exact (Form.cons (Form.const 2) (Form.const 4) (put.widen (by omega : d+5 ≤ d+6))).change
    (by
      intro x h
      rw [fields_eq h.1.symm _ (move x.bottom (o x)),fields_eq h.1.symm _ (gate x.bottom (o x)),
        ← pow_mul, Nat.mul_comm (Bus.moveBits x.bottom), ← h.1]
      rfl)

end Emit

namespace Access

def assembled {m : ℕ} (p : Plan)
    (box : RegisterOut m 246 (fun x => (p.call x).effect.mail))
    (wide : Emit.Rows m 250 (fun x => (p.call x).effect.orders))
    (mode : Flag m 253 (fun x => updateBranch x.s (looks (input x)).center.head)) :
    Literal p m :=
  ⟨RegisterOut.assemble box,(Emit.produce wide).add mode⟩

end Access
end
end Gacs.Paper.Uniform.Live
