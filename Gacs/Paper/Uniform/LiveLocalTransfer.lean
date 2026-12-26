module

public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Uniform.LiveLocalMotion

/-! §§8.10,18.5–19.8. A moving stamp and the *actual* packet
written to the local data band come from the same age of the
same physical neighbor. A move entails a legal in-colony donor.
Next-age holds include the start of an unrelated job. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
open Twelve Seventeen Frontier Template Access Twenty
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t n : ℕ}


def Target (c : Copy) :=
  c.dst.place ≠ .bank c.inner ∧ distinct c

theorem projection {c : Copy} (g : Target c) (x : ℕ) (old : Letter) (o : Orders) :
    let t := c.remember (c.receive x old o)
    t.put = o.put ∧ t.move c.inner = o.move c.inner ∧
      t.action c.inner = o.action c.inner := by
  have ne : c.inner ≠ c.inner+1 := by omega
  simp only [Copy.remember,Orders.act,ite_eq_right ne]
  unfold Copy.receive
  split
  · exact ⟨rfl,rfl,rfl⟩
  split
  · exact ⟨rfl,rfl,rfl⟩
  split
  · exact ⟨rfl,rfl,rfl⟩
  next z f =>
    have neq : c.inner ≠ z := by intro e;apply g.1;rw [e];exact f
    exact ⟨rfl,rfl,ite_eq_right neq⟩

variable {root : Turn.seat s.next x = 0} {y : Wave.Triple s}
    (h : Colonies v d) (reads : TwoReads v d root y) (a : inside s.next i)
    {l : Leg} (r : Day v y n l)
variable (md : p.mode = .guarded) (dry : ∀ z, Bare (p.codec z).wide)

variable (room : Slot.boxes ≤ mailCount s)

variable (progress : l.tick ≠ 0) (run : l.route.src.start ≠ l.route.dst.start)
include h reads a r progress run

theorem moveStamp {e : Stamp} {w : ℕ}
    (go : decideMove l.route i (stream v d x n l.route) = .move e w) :
    inside s.next (i+sign (!l.route.travel)) ∧
      stream v d x (n+1) l.route i = some e ∧
      stream v d x n l.route (i+sign (!l.route.travel)) = some e := by
  have f := fromBehind _ _ _ go
  have ok : inside s.next (i+sign (!l.route.travel)) := by
    by_contra bad
    rw [stream,ite_eq_right bad] at f
    contradiction
  refine ⟨ok,stampEnd h reads a r ?_ ?_,f⟩
  · rw [transition h reads a r progress run,go];rfl
  rw [← f,stream,ite_eq_left ok]
  exact valid _ _ _ _ _ _

theorem rowCurrent (u : Target l.route) :
    let c := l.route
    let t := atEnd s.next i n
    let z := outgoing v d x i t y n
    let o := Gacs.Paper.Uniform.Live.Deck23.lanesOf s.next (d.port v x t i) {}
    let e := decideMove c i (stream v d x n c)
    let a := c.dispatch e (past (edgesAt v d x i t c.travel) (!c.travel)) o
    z.put = a.put ∧ z.move c.inner = a.move c.inner ∧ z.action c.inner = a.action c.inner := by
  dsimp only
  rw [jobEnd a r,transition h reads a r progress run]
  exact projection u _ _ _

include md dry

theorem moveBody (u : Target l.route) {e : Stamp} {w : ℕ}
    (go : decideMove l.route i (stream v d x n l.route) = .move e w) :
    let c := l.route
    body room v d x i (date s.next i (n+1)) c.travel false =
      body room v d x (i+sign (!c.travel)) (date s.next (i+sign (!c.travel)) n) c.travel false := by
  let t := atEnd s.next i n
  let c := l.route
  let b := past (edgesAt v d x i t c.travel) (!c.travel)
  let o := Gacs.Paper.Uniform.Live.Deck23.lanesOf s.next (d.port v x t i) {}
  let z := outgoing v d x i t y n
  have f := rowCurrent h reads a r progress run u
  dsimp only at f
  rw [go] at f
  have g : z.put = none := f.1.trans (startClear _ _).1
  have q : z.move c.inner = some (!c.travel,c.inner + b.toNat) := by
    rw [show z.move c.inner = _ from f.2.1]
    exact ite_eq_left rfl
  have keep : z.action c.inner = .keep :=
    f.2.2.trans (Prod.mk.inj ((startClear _ _).2 c.travel false)).2
  have there := (moveStamp h reads a r progress run go).1
  have step := rowRead h reads a r.now (last s.next i n).1 md dry (laneBox room c.travel false)
    (laneBox room c.travel b) (some (!c.travel))
    (by change without z _;simp [without,g])
    (show (z.move c.inner,z.action c.inner) = _ by rw [q,keep];rfl)
  rw [fromAddr,add_assoc,(last s.next i n).2] at step
  exact step.trans (sideBody room h reads a md dry r u.2 _ there)

theorem transfer (u : Target l.route) {e : Stamp} {w : ℕ}
    (go : decideMove l.route i (stream v d x n l.route) = .move e w) :
    let c := l.route
    let j := i + sign (!c.travel)
    inside s.next j ∧
    (stream v d x (n+1) c i,body room v d x i (date s.next i (n+1)) c.travel false) =
      (stream v d x n c j,body room v d x j (date s.next j n) c.travel false) ∧
    stream v d x n c j = some e := by
  obtain ⟨g,y,z⟩ := moveStamp h reads a r progress run go
  exact ⟨g,Prod.ext (y.trans z.symm) (moveBody h reads a r md dry room progress run u go),z⟩

end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy

