module

public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Uniform.LiveOutside
public import Gacs.Paper.Uniform.LiveScalarCommitted

/-! §19.7. The Hold vote on the last Compute call reads all three saved scalar candidates. The idle codec at that call allows the same physical selection for both programs. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Scalar
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n k j r : ℕ} {y : Wave.Triple s}

open Pulse Pulse.BusRun
theorem select (advance : Bool) (codec : Need → Rows) {i : Ten.Input View} {s : Level} (C : ℕ)
    (z : i.center.head.member = true) (stop : i.center.head.age+1 = s.process)
    (cost : 2+2*((C+42)*s.Q)+2*s.Q ≤ Eval.unit s) :
    (issueWith codec s ⟨.guarded,C,Access.utility s.next⟩ i false advance).mail.narrow 8 =
      (issueWith wires s ⟨.guarded,C,Access.utility s.next⟩ i false advance).mail.narrow 8 := by
  let y := i.center
  let j : Visit := ⟨s,y.head.addr,C⟩
  have b : j.issue (Access.utility s.next) y.head y.old.votes.order = blank := by
    rw [Visit.issue,ite_eq_right (fun h => (show y.head.age < j.s.process by
      change i.center.head.age < s.process;omega).not_ge h.1),ite_eq_left z]
    exact finalBlank j cost _ stop
  change (⟨s,i.center.head.addr,C⟩ : Visit).issue (Access.utility s.next)
    i.center.head i.center.old.votes.order = blank at b
  rw [Gacs.Paper.Uniform.Live.Deck23.issue_late s codec _ i false advance _ (by have := stages s; omega),
    Gacs.Paper.Uniform.Live.Deck23.issue_late s wires _ i false advance _ (by have := stages s; omega)]
  simp only [rawIssue,b,Protection.before (show i.center.head.age < s.process by omega)]
  rfl

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (mode : p.mode = .guarded) (reads : TwoReads v d root y)
include h mode reads

set_option maxHeartbeats 1000000 in
theorem holdHere (a : Wave.inside s.next i) :
    (d.memo v x (entry s.next i) i).narrow 8 =
      elect (bankAt v d x i (entry s.next i-1)) := by
  let T := entry s.next i - 1
  obtain ⟨pos,b,_,_,_⟩ := Wave.arrival s.next a
  have c := (h.sound T (by unfold T;omega) (warmEntry _ _)).clock
  let z := d.site v x T i
  have stage := stages s.next
  have e : Wave.count s.next i T = s.next.process-1 := by
    unfold T;rw [entry_date,last_count];omega
  have age : (current z.blur).head.age = s.next.process-1 :=
    (Seed.located c root a).2.trans (by rw [e,Nat.mod_eq_of_lt (by omega)])
  have pre : (current z.blur).head.age+1 = s.next.process := by omega
  have cut : Access.cut z.blur = false := by
    rw [Access.cut,decide_eq_false_iff_not]
    intro bad
    have late : (current z.blur).head.age = s.next.U-1 := bad.1.1
    omega
  have member : (current z.blur).head.member = true := by
    change decide (z.data.center.2.1.kind = .member) = true
    exact decide_eq_true (Seed.member c x i)
  have w := (Seed.returned c x i reads.cost).narrow 8 (by decide)
  have cfg : p.cfg z.blur.s = ⟨.guarded,p.setup,Access.utility s.next.next⟩ := by
    unfold Plan.cfg;rw [mode];rfl
  have z₁ : (d.memo v x (entry s.next i) i).narrow 8 = (p.call z.blur).effect.mail.narrow 8 := by
    nth_rw 1 [← Nat.sub_add_cancel pos]
    exact w
  rw [z₁,Access.reply,cut,cfg]
  exact (select (i:=Live.looks (Access.input z.blur)) (adv z.blur) p.codec p.setup member pre reads.cost.quarter.2).trans
    (selectHold (adv z.blur) (i:=Live.looks (Access.input z.blur)) p.setup member pre reads.cost.quarter.2)

variable (setup : p.setup = 305)
    (cap : Slot.boxes ≤ mailCount s) (ok : Height.Scale s.plan r)
    (codec : p.codec = Syntax.program)
include setup cap ok codec

theorem hold (j : Draw.Strip s) :
    (d.memo v x (entry s.next j.val) j.val).narrow 8 = deterministic v y j := by
  rw [holdHere h mode reads (Proc.room reads.cost j)]
  obtain ⟨bad,g⟩ := reads.two
  let q := bankAt v d x j.val (entry s.next j.val-1)
  have f : elect q = Eval.count q := by
    unfold elect Live.majority Eval.count Nine.vote
    cases q 0 <;> cases q 1 <;> cases q 2 <;> rfl
  exact f.trans (Eval.two q _ bad (fun l good => voted h reads codec mode setup cap ok l (g l good) j))


end
end Gacs.Paper.Uniform.Live.Parity.Scalar
