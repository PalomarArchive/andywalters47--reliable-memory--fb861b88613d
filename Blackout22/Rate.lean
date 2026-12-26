module

public import Blackout22.Temperature

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Phase.Shore
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage

variable {g : Goal} {j : MachineStage g} {o x y X : ℤ} {a b t v u h r l z c : Time}
    {i m n k q D : ℕ} {e : j.New}

variable {w s p : Time}

open Spine
variable {d : Bool}

open Flank (P cost)
open Pace

theorem allowed (ed : Strip j o d i a t) :
    Stage.inside j.s (Spine.edge j.s d i) Twelve.reach := by
  have l := ed.left
  have r := ed.right
  cases d <;> simp only [Stage.inside,Spine.edge, Bool.false_eq_true, ↓reduceIte,Twelve.reach,delta] <;> omega

theorem thawed (ed : Strip j o d i a t)
    (safe : j.pitchGuard o a t) (floor : a+20000000000*j.s.high ≤ s) (good : cost j o d i s t)
    (early : s ≤ v+131000000*j.s.high) (late : v ≤ s+131000000*j.s.high) (done : v ≤ t)
    (margin : s+5000000000*j.s.high ≤ t) :
    (j.A.F (j.A.h (P j o d i) v)).frozen.val = 0 := by
  have pos := Damage.positive j.s
  have origin : a+3000*j.s.high ≤ v := by
    rify at floor early pos ⊢; linarith only [floor,early,pos]
  have base : 3000*j.s.high ≤ v := le_add_self.trans origin
  obtain ⟨u,span⟩ := exists_add_of_le base
  rw [add_comm] at span
  have uv : u ≤ v := le_self_add.trans span.ge
  have au : a ≤ u := by rify at span origin ⊢;linarith only [span,origin]
  have long : j.pinTime u Twelve.reach ≤ v := by
    change u + (((21:ℕ):Time)*tau (128+1) j.s.high+((42:ℕ):Time)*tau 1 j.s.high) ≤ v
    norm_num [tau]
    rify at span pos ⊢;linarith only [span,pos]
  have on := allowed ed
  have site (m) (loc : Stage.around (Spine.edge j.s d i) 64 m) : m < j.s.Q := by
    have l := ed.left
    have r := ed.right
    unfold Stage.around at loc
    cases d <;> simp only [Spine.edge, Bool.false_eq_true, ↓reduceIte] at loc <;> omega
  have row (m) (loc : Stage.around (Spine.edge j.s d i) 64 m) (z) (date : z ∈ Set.Icc u v) :=
    ordinary ed floor good (v:=z)
      (by have h := date.1; rify at h early span pos ⊢;linarith only [h,early,span,pos])
      (date.2.trans late) margin loc
  have run (m) (loc : Stage.around (Spine.edge j.s d i) 64 m) : MemberRun j.A (pitch j o m) u v :=
    ⟨j.ground,uv,fun z date => (row m loc z date).1.2,
      fun _ date => safe m (site m loc) _ ⟨au.trans date.1,date.2.trans done⟩⟩
  have freed (r : Bool) :
      ¬shortPin r Twelve.reach (j.A.F (j.h (P j o d i) v)).frozen := by
    have no := j.rear_empty (r:=r) (fun m => pitch j o (pitchSide (Spine.edge j.s d i) r m))
      long (fun m l => run _ (pitchSide.around_center (k:=m) r (by unfold Twelve.reach delta at l;omega)))
      (fun _ l => pitchSide.reach on r l)
      (fun _ l _ d => reverseLinks on (fun m loc => (row m loc _ d).2) r l)
    simpa only [pitchSide,Nat.sub_zero,Nat.add_zero,ite_self] using no
  exact Stage.thaw (freed false) (freed true)

theorem localRate (ed : Strip j o d i a t)
    (safe : j.pitchGuard o a t) (floor : a+20000000000*j.s.high ≤ s) (margin : s+5000000000*j.s.high ≤ t)
    (here : belonging j.A o (P j o d i) s)
    (hot : j.s.Q ≤ 8*Phase.phase j (P j o d i) s) :
    LocalRate j o (P j o d i) s t := by
  intro u v uv vt su vs vu
  unfold Pace.block at su vs vu
  have pos := Damage.positive j.s
  have done := le_self_add.trans margin
  have good := paid ed floor done here hot
  have loc : Stage.around (Spine.edge j.s d i) 64 (Spine.edge j.s d i) := by unfold Stage.around;omega
  have early (z) (date : z ∈ Set.Icc u v) : s ≤ z+131000000*j.s.high :=
    su.trans (add_le_add_left date.1 _)
  have late (z) (date : z ∈ Set.Icc u v) : z ≤ s+131000000*j.s.high := date.2.trans vs
  have inTime (z) (date : z ∈ Set.Icc u v) := date.2.trans vt
  have seen (z) (date : z ∈ Set.Icc u v) :=
    (ordinary ed floor good (v:=z) (by have h := early z date;rify at h pos ⊢;linarith only [h,pos])
      (late z date) margin loc).1
  have run : MemberRun j.A (P j o d i) u v := by
    refine ⟨j.ground,uv,fun z date => (seen z date).2,?_⟩
    intro z date
    refine safe _ (edgeInside j.s (by have := ed.right; omega) d) z ⟨?_,inTime z date⟩
    have h := early z date
    rify at h floor pos ⊢;linarith only [h,floor,pos]
  have free (z) (date : z ∈ Set.Icc u v) :=
    thawed ed safe floor good (early z date) (late z date) (inTime z date) margin
  refine ⟨seen u ⟨le_rfl,uv⟩,seen v ⟨uv,le_rfl⟩,Pace.ordered run free ?_,
    MailTime.Coil.paceRate run free vu⟩
  intro z date
  exact young ed floor done here hot (by unfold Stage.around;omega)
    (by have h := early z date;rify at h pos ⊢;linarith only [h,pos])
    (by have h := late z date;rify at h pos ⊢;linarith only [h,pos])
    (inTime z date) (seen z date)

end
end Gacs.Paper.Frontier.Cradle.Glass.Phase.Shore

