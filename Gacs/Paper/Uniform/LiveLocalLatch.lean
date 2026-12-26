module

public import Gacs.Paper.Uniform.LiveLocalIntake

/-! §18.5. The physical destination gets the low *old*
body indicated by its old stamp. A simultaneous replacement
of the stamp, including an incoming peer write, cannot affect
the latched word. For a stack only one index changes. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
open Twelve Seventeen Frontier Template Access Twenty
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t n : ℕ}


variable {Q d₀ d₁ d₂ : ℕ} {c : Copy} {w : Location}

variable {L : Place} {k : ℕ}

theorem Posted.copyOut {o : Orders} (g : Posted c o)
    (z : Box s) (small : z.val < 60) (w : Box s) :
    let next := c.remember (o.take z.val (none,w.val))
    without next z ∧ Quiet.line next z = Mail.read none w.val := by
  have low := small.trans_le (highEnough c)
  have e : z.val ≠ c.inner+1 := by omega
  refine ⟨fun b x => low.ne.trans_eq (g.low b x).symm,?_⟩
  have m : o.move z.val = none := (Prod.mk.inj (g.still _ small)).1
  simp only [Quiet.line,Copy.remember,Orders.act,Orders.take,ite_eq_right e,↓reduceIte,m]
  rfl


variable {root : Turn.seat s.next x = 0} {y : Wave.Triple s}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (dry : ∀ z, Bare (p.codec z).wide)
    (room : Slot.boxes ≤ mailCount s)
include h reads md dry room

variable (a : inside s.next i) {l : Leg} (r : Day v y n l)
include a r

theorem outBank {o : Orders} (g : Posted l.route o) (z : ℕ) (small : z < 60)
    (eq : outgoing v d x i (atEnd s.next i n) y n =
      l.route.remember (o.take z (none,l.route.inner))) (k : ℕ) :
    word v d x i (n+1) (.bank z) k =
      body room v d x i (date s.next i n) l.route.travel false := by
  let toBox : Box s := ⟨z,smallBox room small⟩
  let low := laneBox room l.route.travel false
  have w := g.copyOut toBox small low
  have step := rowRead h reads a r.now (last s.next i n).1 md dry toBox low none
    (by rw [eq];exact w.1) (by rw [eq];exact w.2)
  rw [(last s.next i n).2] at step
  unfold word oldWord
  rw [part_box _ toBox]
  exact step.trans (unchangedBody room h reads a r.now (last s.next i n).1 md dry _ _)

theorem outStack {o : Orders} (nil : o.put = none) (j : Piece s)
    (eq : outgoing v d x i (atEnd s.next i n) y n =
      l.route.remember {o with get := some (j.val,l.route.inner)}) (k : Piece s) :
    word v d x i (n+1) (.stack s.next.P) k.val =
      if j.val = k.val then body room v d x i (date s.next i n) l.route.travel false
      else word v d x i n (.stack s.next.P) k.val := by
  let low := laneBox room l.route.travel false
  have step := pullRow h reads a r.now (last s.next i n).1 md dry j low
    (by rw [eq];rfl) (by rw [eq];exact nil) k
  rw [(last s.next i n).2] at step
  unfold word oldWord
  rw [part_piece _ k]
  by_cases e : j.val = k.val
  · rw [ite_eq_left e,ite_eq_left (Fin.ext e).symm] at *
    exact step.trans (unchangedBody room h reads a r.now (last s.next i n).1 md dry _ _)
  rw [ite_eq_right e]
  rw [ite_eq_right (show k ≠ j from fun a => e (congrArg Fin.val a.symm))] at step
  have fixed := steady h reads a r.now (last s.next i n).1 md dry room
    (show Allocated s (.stack s.next.P) from rfl) (show k.val < (Place.stack s.next.P).w from k.isLt)
    (r.task i a)
  unfold word oldWord at fixed
  rw [part_piece _ k] at fixed
  exact step.trans fixed

theorem latched (progress : l.tick ≠ 0) (track : Direct s.next.Q l.route)
    (wired : Ports s l.route) (z : k < l.route.dst.place.w) :
    let c := l.route
    word v d x i (n+1) c.dst.place k =
      if latchAt c i (stream v d x n c i) = some k then
        body room v d x i (date s.next i n) c.travel false
      else word v d x i n c.dst.place k := by
  obtain ⟨o,g,eq⟩ := intake h reads a r progress track.moving
  dsimp only at eq ⊢
  unfold Copy.receive at eq
  cases e : stream v d x n l.route i with
  | none =>
    simp only [e,latchAt,reduceCtorEq,↓reduceIte] at eq ⊢
    exact fixedNow h reads md dry room a r.now (r.task i a) wired.sink z
      (by rw [eq];exact g.restful wired.sink)
  | some p =>
    simp only [e,latchAt] at eq ⊢
    split at eq
    next skip =>
      simp only [ite_eq_left skip,reduceCtorEq,↓reduceIte]
      exact fixedNow h reads md dry room a r.now (r.task i a) wired.sink z
        (by rw [eq];exact g.restful wired.sink)
    next hit =>
      simp only [ite_eq_right hit,Option.some.injEq]
      have sink := wired.sink
      have size : l.route.targetIndex p < l.route.dst.place.w :=
        Nat.mod_lt _ track.right.pos
      cases b : l.route.dst.place with
      | bank w =>
        rw [b] at sink size z eq
        change k < 1 at z
        change l.route.targetIndex p < 1 at size
        rw [ite_eq_left (show l.route.targetIndex p = k by omega)]
        exact outBank h reads md dry room a r g w sink eq k
      | stack w =>
        have nil := g.noMid wired w b
        rw [b] at sink size z eq
        have val : w = s.next.P := sink
        subst w
        exact outStack h reads md dry room a r nil ⟨_,size⟩ eq ⟨k,z⟩

end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy

