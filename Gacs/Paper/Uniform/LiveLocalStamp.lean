module

public import Gacs.Paper.Uniform.LiveLocalClock

/-! §§8.10,18.5. Both old internal stamps are valid even
if unrelated fields are arbitrary. A valid write survives
the real scalar serialization at the following call. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Store
variable (s : Twelve.Level) (a : Panel) (m : Memory)

theorem oldCourier (z : ℕ) (k : Bool) :
    (header s).optional.ok ((load s a z).courier k) := by
  have g := (format s).valid (z % 2^size s)
  cases k
  · exact g.2.2.2.1.1
  exact g.2.2.2.1.2

theorem courier_back (k : Bool) (g : (header s).optional.ok (m.courier k)) :
    (load s a (store s m)).courier k = m.courier k := by
  rw [load,Nat.mod_eq_of_lt (fits _ _)]
  simp only [store,format,Digits.components,strip,replace,Digits.pair,Digits.via]
  cases k <;> exact (header s).optional.read _ g

end Gacs.Paper.Uniform.Live.Store

namespace Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
open Twelve Seventeen Frontier Template Access Twenty
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t n : ℕ}


def signal (v : Literal p m) (d : Seed s) (x : ℤ) (i : ℤ) (t : ℕ) (k : Bool) :=
  (d.memo v x t i).courier k

theorem valid (v : Literal p m) (d : Seed s) (x i : ℤ) (t : ℕ) (k : Bool) :
    (Store.header s.next).optional.ok (signal v d x i t k) :=
  Store.oldCourier s.next (panel .center (d.site v x t i)) (Access.inner .center (d.site v x t i)) k

variable {root : Turn.seat s.next x = 0} {y : Wave.Triple s}
    (h : Colonies v d) (reads : TwoReads v d root y) (a : inside s.next i)
    (q : active s.next n) (u : during s.next i n t)
include h reads a q u

theorem save {k : Bool} {z : Letter}
    (out : (p.call (d.site v x t i).blur).effect.mail.courier k = z)
    (bound : (Store.header s.next).optional.ok z) :
    signal v d x i (t+1) k = z := by
  let b := reads.cost
  have q₁ := (lengths s.next q).2
  have time := u.time a (by omega)
  have clk := (h.absolute t (by omega)).clock
  have act : Boot.live (d.site v x t i) := by
    unfold Boot.live
    rw [Seed.member clk];decide
  have g := (Control.with_result (d.site v x t i).old
    (d.site v x t i).old.center.2.result).remains act
  rw [Control.put_kind] at g
  obtain ⟨j,eq⟩ := d.previous v x t i
  have w := v.scalar_written (extra m) (suffix m) _ j (b.shape _ rfl)
    (Seed.clean clk _ _) g act.1 le_rfl
  let r := d.site v x (t+1) i
  let f := (p.call (d.site v x t i).blur).effect.mail
  have st : Access.inner .center r % 2^Store.size s.next = Store.store s.next f := by
    unfold r
    rw [eq]
    exact w
  change (Store.load s.next (panel .center r) (Access.inner .center r)).courier _ = z
  have same : Store.load s.next (panel .center r) (Access.inner .center r) =
      Store.load s.next (panel .center r) (Store.store s.next f) := by
    rw [Store.load,st,Store.load,Nat.mod_eq_of_lt (Store.fits _ _)]
  rw [same]
  exact (Store.courier_back _ _ f k (out.symm ▸ bound)).trans out

def edgesAt (v : Literal p m) (d : Seed s) (x i : ℤ) (t : ℕ) (k : Bool) :=
  wavePorts (d.oldInput v x t i) k

theorem holdSignal (early : t < atEnd s.next i n) (k : Bool) :
    signal v d x i (t+1) k = signal v d x i t k := by
  refine save h reads a q u ?_ (valid v d x i t k)
  let z := (d.site v x t i).blur
  have g : Access.adv z = false := (power h root a q u).trans (decide_eq_false early.ne)
  change (carrying z.s (looks (Access.input z)) (Access.selected p z) (assigned p z) (adv z)).1 k = _
  rw [g]
  cases Access.selected p z <;> rfl

theorem backup (l : Leg)
    (call : Access.selected p (d.site v x t i).blur = some l)
    (endNow : t = atEnd s.next i n) :
    signal v d x i (t+1) (!l.route.travel) = signal v d x i t l.route.travel := by
  refine save h reads a q u ?_ (valid v d x i t l.route.travel)
  let z := (d.site v x t i).blur
  have g : Access.adv z = true := (power h root a q u).trans (decide_eq_true endNow)
  change (carrying z.s (looks (Access.input z)) (Access.selected p z) (assigned p z) (adv z)).1 _ = _
  rw [g,call]
  simp only [carrying,Bool.not_beq_self,↓reduceIte,Bool.false_eq_true]
  rfl

end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
