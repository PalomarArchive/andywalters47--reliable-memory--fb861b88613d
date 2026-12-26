module

public import Wait.Side
public import Wait.Wide

/-! CLAUDE_1, 23 December 2026. §13.2, §17.5. A marked member ends its period on one
of three exit sites only. So any member away from these leaves by a paid exit, marked or not, at any age. Hence every clean
patch away from the ends and the middle of a row stands at every date and keeps its stored rails. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Phase
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Ridge Ridge.Barrier Damage

variable {g : Goal} {j : MachineStage g} {o x : ℤ} {a b c t u v z s : Time} {i m n k : ℕ} {d : Bool}

/-- No mark and no age is mentioned. -/
theorem paid_off_center (here : belonging j.A o (pitch j o k) u)
    (off : ¬Control.midway j.s (k:ℤ)) : j.PaidExit (pitch j o k) u := by
  intro w read gone
  refine (exit_kind here.2 read gone).resolve_left (fun h => off ?_)
  have marked : (j.data (pitch j o k) u).core.val.doomed = true := h.2
  have addr : Control.midway j.s (j.data (pitch j o k) u).core.val.addr.val := h.1.near here.2 marked
  have home := here.1
  change pitch j o k - (j.data (pitch j o k) u).core.val.addr.val*(j.s.B:ℤ) = o at home
  have B : (j.s.B:ℤ) ≠ 0 := by exact_mod_cast (limits j.s).2.1.ne'
  unfold pitch Nineteen.place at home
  have eq : (j.data (Nineteen.place j.s o k) u).core.val.addr.val = (k:ℤ) :=
    mul_right_cancel₀ B (by unfold Nineteen.place; linarith only [home])
  rw [← eq]
  exact addr

namespace Flank
open Impact Spine Stage.RecoveryWindow Spread

namespace Side
variable (ed : Side j o d i a t)
include ed

theorem always (s : Time) : cost j o d i s t := by
  intro k loc z _ _ _ here
  have l := ed.left
  have r := ed.right
  have on := (ed.geom (k:=k) (by unfold Stage.around at *; omega)).1
  refine paid_off_center here ?_
  unfold Stage.around at loc
  unfold Control.midway Spine.edge Twelve.center
  cases d <;> simp <;> omega

/-- **The patch is there at every date, linked.** -/
theorem holds (floor : a+20000000000*j.s.high ≤ v) (done : v ≤ t)
    (loc : Stage.around (Spine.edge j.s d i) 64 m) :
    belonging j.A o (pitch j o m) v ∧ j.contact (pitch j o m) true v :=
  ed.ordinary floor (ed.always v) le_self_add le_self_add done loc

theorem holds_run (floor : a+20000000000*j.s.high ≤ u) (uv : u ≤ v) (done : v ≤ t)
    (loc : Stage.around (Spine.edge j.s d i) 64 m) : MemberRun j.A (pitch j o m) u v :=
  ⟨j.ground,uv,fun _ date => (holds ed (floor.trans date.1) (date.2.trans done) loc).1.2,
    fun _ date => ed.guarded loc ⟨(le_self_add.trans floor).trans date.1,date.2.trans done⟩⟩

theorem holds_thawed (floor : a+20000000000*j.s.high ≤ v) (done : v ≤ t) :
    (j.A.F (j.A.h (P j o d i) v)).frozen.val = 0 :=
  ed.thawed floor (ed.always v) le_self_add le_self_add done

/-- **A column keeps its stored rails** as long as its ages do no work. -/
theorem keeps (floor : a+20000000000*j.s.high ≤ u) (uv : u ≤ v) (done : v ≤ t)
    (off : ∀ z ∈ Set.Icc u v, Systematic.Rest.idleAge j.s (posAge j (P j o d i) z)) :
    Caller.Protected (Ribbon.receiver305 g) j (P j o d i) u v :=
  ⟨holds_run ed floor uv done (by unfold Stage.around; omega),
    fun z date => holds_thawed ed (floor.trans date.1) (date.2.le.trans done),off⟩

end Side
end Flank
end
end Gacs.Paper.Frontier.Cradle.Glass.Phase

#print axioms Gacs.Paper.Frontier.Cradle.Glass.Phase.paid_off_center
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Phase.Flank.Side.keeps
