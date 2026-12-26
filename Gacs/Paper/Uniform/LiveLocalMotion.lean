module

public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Uniform.LiveLocalPrev

/-! §18.5. The age-indexed decision is extracted from the
physical call. Exterior sites are assigned no offer, including
at offsets zero and Q−1. No stamp is supplied by the user. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
open Twelve Seventeen Frontier Template Access Twenty
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t n : ℕ}


def stream (v : Literal p m) (d : Seed s) (x : ℤ) (n : ℕ) (c : Copy) (i : ℤ) : Letter :=
  if inside s.next i then signal v d x i (date s.next i n) c.travel else none

def decideMove (c : Copy) (i : ℤ) (r : ℤ → Letter) :=
  let a := r (i+sign c.travel)
  let z := r (i+sign (!c.travel))
  (c.post i.toNat (r i) a).getD (c.move i.toNat (r i) z a)

theorem fromBehind (c : Copy) (i : ℤ) (r : ℤ → Letter) {a : Stamp} {z : ℕ}
    (e : decideMove c i r = .move a z) :
    r (i+sign (!c.travel)) = some a := by
  unfold decideMove at e
  dsimp only at e
  have clear : c.post i.toNat (r i) (r (i+sign c.travel)) = none := by
    cases g : c.post i.toNat (r i) (r (i+sign c.travel)) with
    | none => rfl
    | some u =>
      rw [g,Option.getD_some] at e
      rw [e] at g
      unfold Copy.post at g
      split at g
      · contradiction
      split at g <;> (try simp only at g) <;> split_ifs at g <;> simp at g
  rw [clear,Option.getD_none] at e
  unfold Copy.move at e
  dsimp only at e
  split_ifs at e
  split at e <;> simp_all only [Mutation.move.injEq]
  contradiction

variable {root : Turn.seat s.next x = 0} {y : Wave.Triple s}
    (h : Colonies v d) (reads : TwoReads v d root y) (a : inside s.next i)
    {l : Leg} (r : Day v y n l)

include h reads a r

theorem atCenter :
    (edgesAt v d x i (atEnd s.next i n) l.route.travel).center.mail =
      stream v d x n l.route i := by
  rw [stream,ite_eq_left a]
  exact unchanged h reads a r.now (last s.next i n).1 _

theorem atPeer (k : Bool) :
    readNeighbor s.next (edgesAt v d x i (atEnd s.next i n) l.route.travel) k =
      stream v d x n l.route (i+sign k) := delivered h reads a r k

theorem transition (progress : l.tick ≠ 0) (run : l.route.src.start ≠ l.route.dst.start)
    (o : Orders) :
    let c := l.route
    let u := edgesAt v d x i (atEnd s.next i n) c.travel
    let f := stream v d x n c
    let e := decideMove c i f
    l.step s.next u o =
      (e.replace (f i),c.receive i.toNat (f i) (c.dispatch e (past u (!c.travel)) o)) := by
  let w := edgesAt v d x i (atEnd s.next i n) l.route.travel
  have cur := face_now (root:=root) h a r.now (last s.next i n).1
  have live : w.center.who.member = true := cur.2.2.2
  have site : w.center.who.addr = i := cur.2.1
  have stay : ¬(i < 0 ∨ (s.next.Q:ℤ) ≤ i) := by unfold inside at a;omega
  dsimp only
  unfold Leg.step
  unfold w at live site
  simp only [live,site,Bool.true_or,Bool.not_true,Bool.false_or,
    decide_eq_false stay,Bool.false_eq_true,↓reduceIte,beq_iff_eq,progress,run]
  rw [atCenter h reads a r,atPeer h reads a r,atPeer h reads a r]
  rfl

omit h reads in
theorem jobEnd :
    let t := atEnd s.next i n
    let c := l.route
    outgoing v d x i t y n =
      c.remember (l.step s.next (edgesAt v d x i t c.travel)
        (Gacs.Paper.Uniform.Live.Deck23.lanesOf s.next (d.port v x t i) {})).2 := by
  unfold outgoing
  dsimp only
  rw [r.task i a,decide_eq_true rfl];rfl

theorem stampEnd {z : Letter}
    (e : (l.step s.next (edgesAt v d x i (atEnd s.next i n) l.route.travel)
      (Gacs.Paper.Uniform.Live.Deck23.lanesOf s.next (d.port v x (atEnd s.next i n) i) {})).1 = z)
    (bound : (Store.header s.next).optional.ok z) :
    stream v d x (n+1) l.route i = z := by
  obtain ⟨b,g⟩ := last s.next i n
  let t := atEnd s.next i n
  let w := (d.site v x t i).blur
  rw [stream,ite_eq_left a,← g]
  apply save h reads a r.now b _ bound
  have call : Access.job p w = Live.copy (some l) := (issued h reads a r.now b).trans (r.task i a)
  have go : adv w = true := (power h root a r.now b).trans (decide_eq_true rfl)
  change (carrying w.s (looks (Access.input w)) (Access.selected p w)
    (assigned p w) (adv w)).1 l.route.travel = _
  rw [Access.selected,Access.assigned,call,go]
  simp only [Live.copy,carrying,beq_self_eq_true,↓reduceIte,id_eq]
  have independent (b a : Orders) (s : Level) (l : Leg) (i : Ten.Input Courier) :
      (l.step s i b).1 = (l.step s i a).1 := by
    unfold Leg.step; dsimp only; split_ifs <;> rfl
  exact (independent _ _ _ _ _).trans e

end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy

