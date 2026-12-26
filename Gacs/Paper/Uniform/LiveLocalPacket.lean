module

public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Uniform.LiveLocalBroad

/-! §19.8. A local post may write a payload component to
the low box in the same invocation that backs up that box.
The high write reads the old low value even in that case. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
open Twelve Seventeen Frontier Template Access Twenty
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t n : ℕ}


open Strong (Word)

def without (o : Orders) (n : Box s) := ∀ z, o.put = some z → n.val ≠ z.2

theorem noOffer (w : Bus s) (u : Word w.count) (o : Orders) (n : Box s)
    (g : without o n) : (expected w u o).offer n = none := by
  unfold Command.offer expected
  dsimp only
  cases e : o.put with
  | none => rfl
  | some z =>
    rcases z with ⟨a,b⟩
    have ne : n.val ≠ b := g _ e
    have z : Orders.pick s (some (a,b)) =
        ((Orders.small a : Option (Piece s)) >>= fun j =>
          (Orders.small b : Option (Box s)) >>= fun k => some (j,k)) := rfl
    rw [z]
    by_cases lo : a < s.next.P
    · by_cases hi : b < mailCount s
      · have neq : n ≠ (⟨b,hi⟩ : Box s) := fun e => ne (congrArg Fin.val e)
        simp [Orders.small,lo,hi,neq]
      simp [Orders.small,lo,hi]
    simp [Orders.small,lo]

theorem packetSame (w : Bus s) (u : Word w.count) (a : Ten.Input (Packets s w.packet))
    (o : Orders) (n : Box s) (nil : without o n)
    (g : o.move n.val = none) (h : o.action n.val = .keep) :
    (expected w u o).sent a n = a.center (mailAt n) := by
  rw [Command.sent,noOffer w u o n nil]; simp only [expected,g,h]
  rfl

theorem packetRead (w : Bus s) (u : Word w.count) (a : Ten.Input (Packets s w.packet))
    (o : Orders) (n m : Box s) (nil : without o n) (j : Option Bool)
    (g : (o.move n.val,o.action n.val) = Mail.read j m.val) :
    (expected w u o).sent a n = atSide a j (mailAt m) := by
  have small : Orders.small (n:=mailCount s) m.val = some m :=
    dite_eq_left m.isLt
  cases j with
  | none =>
    have r := Prod.mk.inj g
    have q : Orders.gate s (.copy (none,m.val)) = some (.copy (none,m)) := by
      change (Orders.small (n:=mailCount s) m.val >>= fun b =>
        some (none,b)) >>= (fun z => some (LaneOp.copy z)) = _
      rw [small];rfl
    rw [Command.sent,noOffer w u o n nil]; simp only [expected,r.1,r.2,q]
    rfl
  | some j =>
    have r := Prod.mk.inj g
    have q : Orders.shift s (some (j,m.val)) = some (j,m) := by
      change (Orders.small (n:=mailCount s) m.val >>= fun b => some (j,b)) = _
      rw [small];rfl
    rw [Command.sent,noOffer w u o n nil]; simp only [expected,r.1,q]
    rfl


variable {root : Turn.seat s.next x = 0} {y : Wave.Triple s}
    (h : Colonies v d) (reads : TwoReads v d root y) (a : inside s.next i)
    (q : active s.next n) (u : during s.next i n t)
variable (md : p.mode = .guarded) (dry : ∀ z, Bare (p.codec z).wide)


def outgoing (v : Literal p m) (d : Seed s) (x i : ℤ) (t : ℕ) (y : Wave.Triple s)
    (n : ℕ) :=
  let job := issuedAt v y i n
  Live.merge (carrying s.next (d.oldInput v x t i) job.leg
    (job.assign (Gacs.Paper.Uniform.Live.Deck23.lanesOf s.next (d.port v x t i) {}))
    (decide (t = atEnd s.next i n))).2 ((job.pending.map p.codec).getD {}).wide

include h reads a q u md dry

theorem oldBox (z : Box s)
    (g : without (outgoing v d x i t y n) z)
    (e : ((outgoing v d x i t y n).move z.val,(outgoing v d x i t y n).action z.val) =
      Mail.idle) :
    d.array v (x+i) (t+1) (mailAt z) = d.array v (x+i) t (mailAt z) := by
  have c := (h.absolute t (by have := u.time a (by have := lengths s.next q;omega);omega)).clock
  rw [Seed.next_mail c x i reads.cost z,(broad h reads a q u md dry).1]
  exact packetSame _ _ _ _ z g (Prod.mk.inj e).1 (Prod.mk.inj e).2

theorem rowRead (z w : Box s) (j : Option Bool)
    (g : without (outgoing v d x i t y n) z)
    (e : ((outgoing v d x i t y n).move z.val,(outgoing v d x i t y n).action z.val) =
      Mail.read j w.val) :
    d.array v (x+i) (t+1) (mailAt z) = d.array v (fromAddr (x+i) j) t (mailAt w) := by
  have c := (h.absolute t (by have := u.time a (by have := lengths s.next q;omega);omega)).clock
  rw [Seed.next_mail c x i reads.cost z,(broad h reads a q u md dry).1,← Seed.array_at c x i j]
  exact packetRead _ _ _ _ z w g j e

end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
