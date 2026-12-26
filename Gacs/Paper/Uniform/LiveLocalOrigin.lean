module

public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Uniform.LiveLocalFixed

/-! §§18.5,19.8. The body accompanying each local post is
the actual old payload component or bank word at the sender.
A held stamp retains the corresponding complete packet. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
open Twelve Seventeen Frontier Template Access Twenty
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t n : ℕ}


variable {Q d₀ d₁ d₂ : ℕ} {c : Copy} {w : Location}

variable {root : Turn.seat s.next x = 0} {y : Wave.Triple s}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (dry : ∀ z, Bare (p.codec z).wide)
    (room : Slot.boxes ≤ mailCount s)
include h reads md dry room

variable (a : inside s.next i) {l : Leg} (r : Day v y n l)
    (progress : l.tick ≠ 0) (track : Direct s.next.Q l.route) (wired : Ports s l.route)
include a r progress track wired

theorem keepBody
    (keep : decideMove l.route i (stream v d x n l.route) = .keep) :
    body room v d x i (date s.next i (n+1)) l.route.travel false =
      body room v d x i (date s.next i n) l.route.travel false := by
  let c := l.route
  let t := atEnd s.next i n
  let z := laneBox room c.travel false
  let b := outgoing v d x i t y n
  have f := rowCurrent h reads a r progress track.moving wired.target
  dsimp only at f
  rw [keep] at f
  have g : b.put = none := f.1.trans (startClear s.next (d.port v x (atEnd s.next i n) i)).1
  have idle : (b.move c.inner,b.action c.inner) = Mail.idle :=
    (congrArg₂ Prod.mk f.2.1 f.2.2).trans ((startClear s.next (d.port v x (atEnd s.next i n) i)).2 c.travel false)
  have step := oldBox h reads a r.now (last s.next i n).1 md dry z
    (by change without b _;simp [without,g]) idle
  rw [(last s.next i n).2] at step
  exact step.trans (unchangedBody room h reads a r.now (last s.next i n).1 md dry _ _)

theorem postedBody {e : Stamp}
    (post : decideMove l.route i (stream v d x n l.route) = .post e) :
    body room v d x i (date s.next i (n+1)) l.route.travel false =
      word v d x i n l.route.src.place (l.route.sourceIndex e) := by
  let c := l.route
  let t := atEnd s.next i n
  let z := laneBox room c.travel false
  let b := outgoing v d x i t y n
  let o := Gacs.Paper.Uniform.Live.Deck23.lanesOf s.next (d.port v x t i) {}
  have f := rowCurrent h reads a r progress track.moving wired.target
  dsimp only at f
  rw [post] at f
  have ok : c.sourceIndex e < c.src.place.w := Nat.mod_lt _ track.left.pos
  refine Eq.trans ?_ (steady h reads a r.now (last s.next i n).1 md dry room
    wired.source ok (r.task i a))
  rw [← (last s.next i n).2]
  have allocated := wired.source
  unfold oldWord
  cases w : l.route.src.place with
  | stack f₀ =>
    rw [w] at allocated ok
    have eq : f₀ = s.next.P := allocated
    subst f₀
    have pushed : b.put = some (c.sourceIndex e,z.val) := by
      rw [show b.put = _ from f.1]
      simp only [Copy.dispatch,Copy.write,w];rfl
    let j : Piece s := ⟨c.sourceIndex e,ok⟩
    rw [part_piece _ j]
    exact pushRow h reads a r.now (last s.next i n).1 md dry j z pushed
  | bank k =>
    rw [w] at allocated
    let box : Box s := ⟨k,smallBox room allocated⟩
    simp only [Copy.dispatch,Copy.write,w] at f
    have nil : b.put = none := f.1.trans (startClear s.next (d.port v x (atEnd s.next i n) i)).1
    have move : b.move c.inner = none :=
      f.2.1.trans (Prod.mk.inj ((startClear s.next (d.port v x (atEnd s.next i n) i)).2 c.travel false)).1
    have act : b.action c.inner = .copy (none,k) := f.2.2.trans (ite_eq_left rfl)
    rw [part_box _ box]
    exact rowRead h reads a r.now (last s.next i n).1 md dry z box none
      (by change without b _;simp [without,nil])
      (show (b.move c.inner,b.action c.inner) = _ by rw [move,act];rfl)

end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy

