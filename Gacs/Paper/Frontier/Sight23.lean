module

public import Gacs.Paper.Frontier.Touch23

/-! §18.1. The converse of sight. A neighbour that a real read shows as occupied is occupied,
and above the bottom level a row that reports touching was read from a raw touching pair. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Rail23
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 4600
set_option maxHeartbeats 400000

theorem rawLive {s : Level} {b : ℕ} (q : Ten.Input (Live.Cell s b)) (r : Bool)
    (h : ((Live.looks q).side r).head.live = true) : (q.side r).raw.2.kind.live := by
  by_contra no
  have same : (Control.masked (Live.ports q Live.Cell.raw)).side r = Control.vac s := ite_eq_right no
  change (examine (q.side r) ((Control.masked (Live.ports q Live.Cell.raw)).side r)
    (decide ((Control.masked (Live.ports q Live.Cell.raw)).side r).2.kind.live)).head.live = true at h
  rw [same] at h
  exact (show ¬(Kind.vac : Kind).live by simp [Kind.live]) (of_decide_eq_true h)

theorem rawTouch {s : Level} {b : ℕ} (q : Ten.Input (Live.Cell s b)) (r : Bool)
    (h : (Live.looks q).adjacent r = true) : q.adjacent r = true := by
  by_contra no
  have e : (Live.looks q).adjacent r =
      if q.center.raw.2.kind ≠ .vac ∧ (q.side r).raw.2.kind.live then q.adjacent r else false := rfl
  rw [e] at h
  split at h
  · exact no h
  · exact Bool.noConfusion h

/-- A neighbour shown as occupied by a clean read is occupied. -/
theorem seen (P : Tower) (n : ℕ) (q : Ten.Input (P.floor n).S) (d : Bool)
    (ok : q.side d ∉ (P.floor n).L.bad)
    (h : ((Caller.Field.portsAt P n q).side d).head.live = true) :
    (P.cell n (q.side d)).2.kind.live := by
  cases n with
  | zero =>
    have e : (q.side d).2 = false := Bool.eq_false_iff.mpr ok
    let w := neighborhood P.low (Caller.triple P q)
    let u := Physical.old w
    have q₀ : w.side d = siteLetter P.low (q.side d).1 := by cases d <;> rfl
    have raw : (w.side d).1.2.kind.live := rawLive u d h
    rw [q₀] at raw
    erw [Tower.cell,e]
    exact raw
  | succ n =>
    let x := Caller.upper P n q
    let w := Live.Access.input x.blur
    have c : (w.side d).raw.2.kind.live := rawLive w d h
    have r : (w.side d).raw.2 = (x.blur.data.side d).2.1 := by cases d <;> rfl
    rw [r] at c
    by_contra no
    have vis : ¬((x.data.side d).2.1.kind ≠ .vac ∧ (x.data.side d).2.1.kind ≠ .latent) :=
      fun v => no (Eq.mp (congrArg Kind.live (Caller.upper_kind q d)) v)
    have e : x.blur.data.side d = _ := ite_eq_right vis
    rw [e] at c
    exact (show ¬(Kind.vac : Kind).live by simp [Kind.live]) c

/-- Above the bottom level a row that reports touching was read from a raw touching pair. -/
theorem touched (P : Tower) (n : ℕ) (q : Ten.Input (P.floor n).S) (d : Bool) (up : 0 < n)
    (adj : (Caller.Field.portsAt P n q).adjacent d = true) :
    (Fourteen.ports (P.floor n).L q).adjacent d = true := by
  cases n with
  | zero => omega
  | succ n =>
    let x := Caller.upper P n q
    have h : (Live.Access.input x.blur).adjacent d = true := rawTouch (Live.Access.input x.blur) d adj
    by_cases v : q.center.2.1.kind ≠ .vac ∧ ((x.data.side d).2.1.kind ≠ .vac ∧ (x.data.side d).2.1.kind ≠ .latent)
    · have here : (Live.Access.input x.blur).adjacent d = q.adjacent d := ite_eq_left v
      change (if _ then q.adjacent d else false) = true
      exact (ite_eq_left ⟨v.1,Eq.mp (congrArg Kind.live (Caller.upper_kind q d)) v.2⟩).trans (here.symm.trans h)
    · have here : (Live.Access.input x.blur).adjacent d = false := ite_eq_right v
      exact Bool.noConfusion (here.symm.trans h)

#print axioms seen
#print axioms touched
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Rail23
