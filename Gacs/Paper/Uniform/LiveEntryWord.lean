module

public import Gacs.Paper.Uniform.LiveFinalCompute

/-! §§19.5–7. The lower line actually votes every bit
of the deterministic successor, including its utility fields
and the zero Rand position. This is the old-register read
at the first Process, before the later random overlay. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access
open scoped Classical
noncomputable section

open Seventeen Desk Desk.Wave
open scoped Template.Eval

open Frontier
variable {s : Level} {p : Plan} {m : ℕ} {v : Literal p m} {d : Seed s}
    {x i : ℤ} {y : Wave.Triple s} {t : ℕ}

variable {root : Turn.seat s.next x = 0} {r : Fin 3}


variable (h : Colonies v d) (codec : p.codec = wires)
    (mode : p.mode = .guarded) (reads : TwoReads v d root y)
include h codec mode reads

set_option maxHeartbeats 1000000 in
theorem holdAt (a : Wave.inside s.next i) :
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
  rw [z₁,Access.reply,cut,codec,cfg]
  exact selectHold (adv z.blur) (i:=looks (input z.blur)) p.setup member pre reads.cost.quarter.2

theorem atProcess (j : Fin (task y).q) :
    (d.memo v x (entry s.next j.val) j.val).narrow 8 =
      Desk.answer (machine v) (task y) j := by
  have a : Wave.inside s.next j.val :=
    ⟨by omega,Int.ofNat_lt.mpr (j.isLt.trans reads.cost.narrow)⟩
  rw [holdAt h codec mode reads a]
  obtain ⟨bad,g⟩ := reads.two
  let q := bankAt v d x j.val (entry s.next j.val-1)
  have f : elect q = Eval.count q := by
    unfold elect Live.majority Eval.count Nine.vote
    cases q 0 <;> cases q 1 <;> cases q 2 <;> rfl
  refine f.trans (Eval.two q _ bad (fun r good => ?_))
  exact byVote h codec reads.cost (g r good) j (atFirst reads.cost j.val r).2.2
    (Nat.sub_le _ _)

theorem wholeHeader :
    (fun j : Fin ((task y).trailer+1) =>
      (d.memo v x (entry s.next j.val) j.val).narrow 8) =
    Desk.narrow (s:=s.next) (a:=slots Access.fixed s.next)
      (false,Table.output (machine v) (task y)) := by
  refine Eq.trans ?_ (Desk.information (task y) (machine v) reads.clean)
  funext j
  exact atProcess h codec mode reads ⟨j.val,by have := narrow_room (task y); omega⟩


end
end Gacs.Paper.Uniform.Live.Systematic
