module

public import Harbor23.DryPaint23
public import Harbor23.StudioTone

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1650000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Stage.Launch

variable {g : Goal} {j : MachineStage g} {x : ℤ} {b : Time}

/-- This is the writer's interface, for a uniform nonmember print
on the two actual successful computations only. The emission is at w. -/
def EmitsTone (j : MachineStage g) (o : ℤ) :=
  ∀ v w hue d, Studio j o v w hue →
    Two (a:=Ribbon.receiver305 g) j o v w →
    (∀ i < j.s.Q, ∀ r ∈ Set.Icc v w, tone (atCell j.A ⟨pitch j o i,r⟩) = d) →
    Duet.Letters (g:=g) j o w d (fun _ => 0)

theorem emitsTone (j : MachineStage g) (o : ℤ) : EmitsTone j o := by
  intro v w hue d row two toneAll
  have same : inkAt j o w = d := toneAll 0 (by have := (stages j.s).1; omega) w
    ⟨row.inside.le,le_rfl⟩
  rw [←same]
  intro f _ k
  exact dated (Ribbon.receiver305 g) j row two f k

theorem readTone (init : j.startBirth) (seen : MailTime.seen g j) (e : j.New)
    (own : LastOwner (g:=g) j e.x x b e.v) (short : e.v ≤ b+9000000*halfRead j.s)
    (clear : j.clearBand e.x e.a e.v) (sync : Sync j) :
    ∃ u, u+500*(j.s.Q:Time)*j.s.high = b ∧ u < b ∧
      let cell := atCell j.A ⟨x,u⟩
      Twelve.colony x cell.toHead = e.x ∧ Mature cell (768*j.s.Q) ∧ beforeFinish cell ∧
      ∃ v w, Studio j e.x v w cell.color ∧ Two (a:=Ribbon.receiver305 g) j e.x v w ∧
        (∀ i < j.s.Q, ∀ r ∈ Set.Icc v w, tone (atCell j.A ⟨pitch j e.x i,r⟩) = tone cell) ∧
        (Duet.Letters (g:=g) j e.x w (tone cell) (fun _ => 0) →
         j.U.L.present e.read) := by
  obtain ⟨p,a,w,u,date,prev,base,old,role,seed,read⟩ := dryPaint init seen e own short clear
  obtain ⟨v,row,two⟩ := seed.execute
  refine ⟨u,date,prev,base,old,role,v,w,row,two,?_,read _⟩
  have hi := seed.date
  have lo := seed.quote
  have eq : w+oldLag j.s j.s.Q = u := by
    unfold oldLag
    rw [mul_assoc] at hi date
    rw [mul_left_comm _ 533]
    rify at hi date ⊢;linarith only [hi,date]
  have span : u ≤ a+reachSpan j.s := by
    apply le_trans prev.le
    rw [lo,reachSpan,mul_assoc,mul_assoc 10000000]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have scan := seed.window.survey (prev.le.trans own.2.1)
    (seed.start.trans (le_self_add.trans (seed.past.le.trans (le_self_add.trans eq.le)) |>.trans le_self_add))
    seed.floor span
  have full := Splice.shade j sync (Ridge.Sprout.funds j) scan base old (by omega)
    seed.past eq.le
  intro i on r hr
  exact (studioTone row on hr).trans ((full i on).2 w seed.past le_rfl)

end
end Gacs.Paper.Frontier.Cradle.Glass
