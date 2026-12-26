module

public import Gacs.Paper.Uniform.LiveWiring

/-! §9.9. Compile a short branch in front of an existing long
branch using the actual stack height of the ordinary conditional.
The number of simultaneously live temporaries is the maximum of
the tail, short branch plus one, and test plus two. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
noncomputable section
variable {d w k n i j t u v r : ℕ}

open Template
open scoped Classical
namespace Syntax
variable {m : ℕ} 

variable {p : Sample → Prop} [DecidablePred p] {y z : Sample → Orders}

def field (f : Orders → ℕ) (c : Test m d p)
    (a : Form m (d+1) (fun t => f (y t))) (b : Form m (d+2) (fun t => f (z t))) :
    Form m (d+2) (fun t => f (if p t then y t else z t)) where
  value t := if c.value t = 0 then b.value t else a.value t
  code :=
    { term := .choose c.code.term a.code.term b.code.term
      small := by
        rw [Expr.height]
        exact max_le (max_le b.code.small (Nat.succ_le_succ a.code.small))
          (Nat.succ_le_succ (Nat.succ_le_succ c.code.small))
      names t := ⟨c.code.names t,a.code.names t,b.code.names t⟩
      correct t := by
        rw [Expr.read,c.code.correct]
        split <;> first | exact a.code.correct _ | exact b.code.correct _ }
  right t h := by
    rw [c.right t h,a.right t h,b.right t h]
    by_cases q : p t <;> simp [q]

def branch (c : Test m d p) (a : Wiring m (d+1) y) (b : Wiring m (d+2) z) :
    Wiring m (d+2) (fun t => if p t then y t else z t) := by
  let e := fun (f : Orders → ℕ) => field (y:=y) (z:=z) f c
  let pair := fun (f : Orders → Pair) (x : Duo m (d+1) (fun t => f (y t)))
      (w : Duo m (d+2) (fun t => f (z t))) =>
    (⟨e (fun o => (f o).isSome.toNat) x.present w.present,
      e (fun o => ((f o).getD (0,0)).1) x.piece w.piece,
      e (fun o => ((f o).getD (0,0)).2) x.slot w.slot⟩ :
        Duo m (d+2) (fun t => f (if p t then y t else z t)))
  let link := fun (f : Orders → Ref) (x : Link m (d+1) (fun t => f (y t)))
      (w : Link m (d+2) (fun t => f (z t))) =>
    (⟨e (fun o => (f o).1.isSome.toNat) x.peer w.peer,
      e (fun o => ((f o).1.getD false).toNat) x.direction w.direction,
      e (fun o => (f o).2) x.index w.index⟩ :
        Link m (d+2) (fun t => f (if p t then y t else z t)))
  exact ⟨pair Orders.put a.put b.put,pair Orders.get a.get b.get,
    fun i => link (fun o => placeOf (o.move i)) (a.move i) (b.move i),
    fun i => ⟨e (fun o => (o.action i).opcode) (a.act i).code (b.act i).code,
      fun j => link (fun o => (o.action i).pin j) ((a.act i).source j) ((b.act i).source j)⟩⟩

end Syntax


end
end Gacs.Paper.Uniform.Live.Parity

