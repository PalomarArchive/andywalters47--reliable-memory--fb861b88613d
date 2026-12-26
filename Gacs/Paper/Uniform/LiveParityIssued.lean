module

public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Uniform.LiveCold23
public import Gacs.Paper.Uniform.LiveParityVacant
public import Gacs.Paper.Uniform.LiveOutside

/-! §§19.1,19.7. A pure coding request during ordinary
work uses the active site's unmodified program. The source and
destination rules exclude the last decision call and Finish. -/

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

/-- The clock, membership and task facts of one coding request. -/
structure Booked (p : Plan) (x : Sample) (u : Need) : Prop where
  mode : p.mode = .guarded
  seen : ∀ j, Access.sees x j = true
  member : (current x).head.member = true
  time : x.s.compute ≤ (current x).head.age
  vote : (current x).head.age+1 ≠ x.s.process
  finish : Access.cut x = false
  task : Access.job p x = { pending := some u }

def narrowAt (p : Plan) (Z : Sample) (U : Need) :=
  Live.merge (Live.mirror (Gacs.Paper.Uniform.Live.Deck23.lanesOf Z.s (Access.pre Z) {}))
    (scalarJob U (p.codec U).narrow)

/-- The narrow rail carries the request's own scalar row on every bit which the mail leaves alone. -/
def Railed (p : Plan) (x : Sample) (u : Need) : Prop :=
  ∃ o : Orders, (p.call x).effect.mail.narrow = weave (looks (Access.input x)) o ∧ o.put = none ∧
    ∀ k, clearAt (Gacs.Paper.Uniform.Live.Deck23.lanesOf x.s (Access.pre x) {}) k →
      (scalarJob u (p.codec u).narrow).move k = none →
      o.move k = none ∧ o.action k = (scalarJob u (p.codec u).narrow).action k

variable {Z : Sample} {U : Need}

section
variable (h : Booked p Z U)
include h

theorem Booked.ending :
    Access.endingOps p Z = Gacs.Paper.Uniform.Live.Deck23.lanesOf Z.s (Access.pre Z) {} := by
  have base : Access.initialOps p.mode Z = Gacs.Paper.Uniform.Live.Deck23.lanesOf Z.s (Access.pre Z) {} := by
    rw [h.mode]; exact Access.initial_late h.time
  have c : (clock Z.s (current Z).head.age).closing = false := decide_eq_false h.vote
  simp only [Access.endingOps,Access.carry,Access.selected,Access.assigned,h.task,base,
    h.finish,h.member,hold,c,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  rfl

theorem Booked.wide :
    (p.call Z).effect.orders = Live.merge (Gacs.Paper.Uniform.Live.Deck23.lanesOf Z.s (Access.pre Z) {})
      (p.codec U).wide := by
  rw [Access.orders,visible_on _ _ h.seen,h.ending]
  rw [wideOps,codecRows,Access.pending,h.task];rfl

theorem Booked.narrow
    (out : ¬(Protection.begin (Access.visit p Z) ≤ (current Z).head.age ∧
      (current Z).head.age < Protection.endAt (Access.visit p Z))) :
    (p.call Z).effect.mail.narrow = weave (looks (Access.input Z)) (narrowAt p Z U) := by
  rw [Access.wovenAll (Access.cold_late h.time),Protection.outside out,visible_on _ _ h.seen,h.ending]
  rw [narrowAt,narrowOps,codecRows,Access.pending,h.task];rfl

/-- Inside the protection window the protected arm alone is on the narrow rail. -/
theorem Booked.within
    (on : Protection.begin (Access.visit p Z) ≤ (current Z).head.age)
    (off : (current Z).head.age < Protection.endAt (Access.visit p Z)) :
    (p.call Z).effect.mail.narrow = weave (looks (Access.input Z))
      (Protection.branch (Frontier.Binary.width Z.s.next + utility Z.s.next) p.codec
        (Access.visit p Z) ((current Z).head.age - Protection.begin (Access.visit p Z))) := by
  rw [Access.wovenAll (Access.cold_late h.time),Protection.route,ite_eq_left (by
    rw [h.member,Bool.true_and,decide_eq_true_eq]
    exact ⟨on,off⟩),visible_on _ _ h.seen]

theorem Booked.railed
    (out : ¬(Protection.begin (Access.visit p Z) ≤ (current Z).head.age ∧
      (current Z).head.age < Protection.endAt (Access.visit p Z))) : Railed p Z U :=
  ⟨narrowAt p Z U,h.narrow out,rfl,fun _ c mv => (c.mirror.row mv).2⟩

/-- Inside the window the request still owns the rail when the arm issues the same row. -/
theorem Booked.railedIn
    (on : Protection.begin (Access.visit p Z) ≤ (current Z).head.age)
    (off : (current Z).head.age < Protection.endAt (Access.visit p Z))
    (agree : Protection.branch (Frontier.Binary.width Z.s.next + utility Z.s.next) p.codec
      (Access.visit p Z) ((current Z).head.age - Protection.begin (Access.visit p Z)) =
        (p.codec U).narrow)
    (np : ∀ b, U.scope ≠ .payload b) (nil : (p.codec U).narrow.put = none) : Railed p Z U := by
  have e : scalarJob U (p.codec U).narrow = (p.codec U).narrow := by
    unfold scalarJob
    split
    · next b q => exact (np b q).elim
    rfl
  refine ⟨(p.codec U).narrow,?_,nil,fun _ _ mv => ?_⟩
  · rw [h.within on off,agree]
  rw [e] at mv ⊢
  exact ⟨mv,rfl⟩

theorem Booked.row (b : own k) (mv : (p.codec U).wide.move k = none) :
    let o := (p.call Z).effect.orders
    o.put = none ∧ o.move k = none ∧ o.action k = (p.codec U).wide.action k := by
  dsimp only
  rw [h.wide]
  exact (link Z.s (Access.pre Z) b).row mv

end

/-- A coding request with its narrow rail. A payload request claims nothing about the scalar rail. -/
structure Issued (p : Plan) (x : Sample) (u : Need) : Prop extends Booked p x u where
  rail : (∀ b, u.scope ≠ .payload b) → Railed p x u

theorem pin_row (b : own k) (mv : (scalarJob U (p.codec U).narrow).move k = none) :
    let o := narrowAt p Z U
    o.put = none ∧ o.move k = none ∧ o.action k = (scalarJob U (p.codec U).narrow).action k :=
  (link Z.s (Access.pre Z) b).mirror.row mv


end Pulse.BusRun

end
end Gacs.Paper.Uniform.Live.Parity

