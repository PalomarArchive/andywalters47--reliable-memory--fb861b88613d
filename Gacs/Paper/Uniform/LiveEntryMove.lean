module

public import Gacs.Paper.Uniform.LiveEntryCall

/-! §19.5. Each physical low bit obeys all projected preparation
moves on its own repeated call dates. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Recover
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}

theorem counting (w : Bus s) (u : Strong.Word w.count) (r : Ten.Input (Packets s w.packet))
    (o : Orders) (k l m n : Box s) (nil : o.put = none)
    (e : (o.move k.val,o.action k.val) =
      (none,Act.vote (none,l.val) (none,m.val) (none,n.val))) :
    ∀ j, (expected w u o).sent r k j = Live.majority (r.center (mailAt l) j)
      (r.center (mailAt m) j) (r.center (mailAt n) j) := by
  have f := Prod.mk.inj e
  have g : Orders.gate s (Act.vote (none,l.val) (none,m.val) (none,n.val)) =
      some (.vote (none,l) (none,m) (none,n)) := by
    simp only [Orders.gate,sourceBox]
    rfl
  rw [Command.sent,noOffer w u o k (by simp [without,nil])]
  simp only [expected,f.1,f.2,g]
  intro j
  rfl

variable {root : Turn.seat s.next x = 0} {y : Wave.Triple s}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s)
    (room : Slot.boxes ≤ mailCount s)
    (r : Wave.inside s.next i)
    (lo : s.next.compute ≤ Wave.count s.next i t)
    (hi : t < date s.next i s.next.process)

include h reads md cd room r

set_option maxHeartbeats 900000 in
include lo hi in
theorem eachMove (ord : p.codec = wires ∨ Parity.Warp.ordinary (first s.next p i t)) :
    Moves (first s.next p i t) (point v d x i t) (point v d x i (t+1)) := by
  have c := timed h r lo hi
  let o := (p.call (d.site v x t i).blur).effect.orders
  constructor
  · intro k hk act
    obtain ⟨off,quiet⟩ := action (root:=root) h md cd r lo hi ord hk act
    have kk : k < 30 := by have := size hk;omega
    rw [Repair.observed _ _ _ _ _ room kk,Repair.observed _ _ _ _ _ room kk,Seed.next_mail c x i reads.cost]
    exact packetSame _ _ _ o (lower room kk) (by unfold o;simp [without,off])
      (Prod.mk.inj quiet).1 (Prod.mk.inj quiet).2
  · intro k a hk ha act
    obtain ⟨off,copy⟩ := action (root:=root) h md cd r lo hi ord hk act
    have kk : k < 30 := by have := size hk;omega
    have ab : a < 30 := by omega
    rw [Repair.observed _ _ _ _ _ room kk,Repair.observed _ _ _ _ _ room ab,Seed.next_mail c x i reads.cost]
    exact packetRead _ _ _ o (lower room kk) (lower room ab) (by unfold o;simp [without,off]) none copy
  intro k hk act
  obtain ⟨off,take⟩ := action (root:=root) h md cd r lo hi ord hk act
  have kk : k < 30 := by have := size hk;omega
  rw [Repair.observed _ _ _ _ _ room kk,Repair.observed _ _ _ _ _ room (show 19 < 30 by decide),
    Repair.observed _ _ _ _ _ room (show 20 < 30 by decide),Repair.observed _ _ _ _ _ room (show 21 < 30 by decide),
    Seed.next_mail c x i reads.cost]
  exact counting ((slots Access.fixed s).bus s) (v.out (extra m) (suffix m) (d.site v x t i))
    (d.pack v x t i) o (lower room kk) (lower room (b:=19) (by decide))
    (lower room (b:=20) (by decide)) (lower room (b:=21) (by decide)) off take

def thread (v : Literal p m) (d : Seed s) (x i : ℤ) (j : Fin (Seed.width s)) (t : ℕ) :=
  pinsAt (point v d x i t) j

include lo hi in
theorem projectCall (ord : p.codec = wires ∨ Parity.Warp.ordinary (first s.next p i t))
    (j : Fin (Seed.width s)) :
    runs (perform ⟨s.next,i,p.setup⟩ (clock s.next (Wave.count s.next i t)))
      (thread v d x i j t) (thread v d x i j (t+1)) :=
  run _ _ _ _ _ (eachMove h reads md cd room r lo hi ord) j

theorem flows (same : p.codec = wires) (j : Fin (Seed.width s)) :
    Flow ⟨s.next,i,p.setup⟩ (thread v d x i j) := by
  refine ⟨?_,r,reads.cost.ready,?_⟩
  · intro t a e
    change t < 132*s.next.process at e
    exact projectCall h reads md cd room r a (by unfold date;omega) (.inl same) j
  intro t _ _ side
  have n : ¬real (Ribbon.adj side) := by cases side <;> unfold real Ribbon.adj <;> decide
  simp only [shifted,thread,pinsAt,ite_eq_right n]


end
end Gacs.Paper.Uniform.Live.Systematic.Recover
