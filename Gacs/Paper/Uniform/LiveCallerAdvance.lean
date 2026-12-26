module

public import Gacs.Paper.Uniform.LiveCallerBridge

/-! §19.11. A member's own clock, old register 8 and saved correction
operand suffice to classify every active narrow call on these four inputs.
The position must be on the physical strip. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Caller
open Twelve Thirteen Seventeen Template Systematic
open scoped Classical Template.Eval Control
noncomputable section
variable {s : Level} {p : Access.Plan} {i : Ten.Input View}

namespace Panel
open Parity Parity.Pulse Parity.Pulse.BusRun Twenty
open Systematic.ReadBack
variable (w : Visit) {a b : ℕ} (c : Command w.s a b) (update : Bool) (t : ℕ)
variable {k r : ℕ}

theorem issued (q : Control.D s) (m : Memory) (aux : ℕ)
    (live : q.kind = .member) (awake : m.votes.order%4 ≠ 1)
    (run : s.process ≤ q.core.val.age.val) (stop : q.core.val.age.val < s.growing) :
    Last.issued q m aux = work (Last.reads q) (symbol s aux m.votes.order)
      (m.votes.order%4 == 3) (q.core.val.age.val-s.process) := by
  have member : (face q m.fresh).member = true := decide_eq_true live
  have germ : (face q m.fresh).germ = false :=
    decide_eq_false (show q.kind ≠ .germ by rw [live];decide)
  have due : (Last.reads q).s.process ≤ (face q m.fresh).age ∧
    (face q m.fresh).age < (Last.reads q).s.growing := ⟨run,stop⟩
  rw [Last.issued,Visit.issue,ite_eq_left due,Visit.proc]
  simp only [member,germ,Bool.false_and,Bool.false_eq_true,ite_false,Bool.not_true,
    beq_iff_eq,awake]
  rfl

theorem step (q : Ten.Input View) (d : Control.D s) (m : Memory)
    (center : q.center.head = face d m.fresh) (prior : q.center.old = m)
    (live : d.kind = .member) (awake : m.votes.order%4 ≠ 1)
    (run : s.process ≤ d.core.val.age.val) (stop : d.core.val.age.val < s.growing)
    (aux : ℕ) (advance : Bool) (pos : Desk.Wave.inside s d.core.val.addr.val)
    (ok : Height.Scale s.plan r) (h : Scalar.core k)
    (out : ¬(Protection.begin (Last.reads d) ≤ d.core.val.age.val ∧
      d.core.val.age.val < Protection.endAt (Last.reads d))) :
    (issueWith Recover.Receiver.program s ⟨.guarded,305,aux⟩ q false advance).mail.narrow k =
      Proc.effect (Proc.event (Last.reads d) (d.core.val.age.val-s.process)) m.narrow k := by
  have member : q.center.head.member = true := by rw [center];exact decide_eq_true live
  have day : s.process ≤ q.center.head.age := by rw [center]; exact run
  have e : selected s ⟨.guarded,305,aux⟩ q = Last.issued d m aux := by
    unfold selected;rw [center,prior];rfl
  have out' : ¬(Protection.begin (⟨s,q.center.head.addr,305⟩ : Visit) ≤ q.center.head.age ∧
      q.center.head.age < Protection.endAt (⟨s,q.center.head.addr,305⟩ : Visit)) := by
    rw [center]; exact out
  have z := execute _ _ _ _ q s aux advance member day
    (e.trans (issued _ _ _ live awake run stop)) out' pos ok h
  rw [prior] at z
  exact z

theorem paid (j : Fin 3) (x : ℤ) :
    let w : Visit := ⟨s,x,305⟩
    s.process + Proc.loadedAt w < PulseIO.opening s j ∧
      PulseIO.opening s j < s.process + Proc.cut w := by
  intro w
  have u := Proc.times w
  have l : Proc.loadedAt w < w.refreshCost+afterRead w := by
    have q := Proc.codePos w
    have eq : afterRead w = Proc.storeAt w := by
      unfold afterRead beforeRead afterPost beforePost startArgs posting ReadBack.fetching Proc.storeAt;omega
    unfold Proc.loadedAt Proc.stamp
    rw [Nat.mul_zero,eq]
    omega
  have e : PulseIO.opening s j = s.process+w.refreshCost+j.val*w.passCost+afterRead w := rfl
  have z := Nat.mul_le_mul_right w.passCost (show j.val ≤ 2 by omega)
  have w₀ := ReadBack.priced w
  have pos := Proc.codePos w
  rw [e]
  unfold Proc.cut at *
  omega

end Panel

end
end Gacs.Paper.Uniform.Live.Caller

