module

public import Estuary23.RangeJobs
public import Gacs.Paper.Frontier.WorkBandAllJobs
public import Gacs.Paper.Frontier.WorkBandDirection

/-! Minimal requirement for applying the physical decision proof, isolating
the two genuine terminal age calls from the later high-clock observation. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


structure BallotSpan (j : Stage D δ) (o : ℤ) (lo hi : Time) (pivot : ℕ) : Prop
    extends ReceiverSpan j o lo hi pivot false where
  after : ∀ {i}, i < j.s.Q → j.s.process < heightAt j o i hi

theorem Stretch.ballot (b : Stretch j o lo hi pivot) : BallotSpan j o lo hi pivot :=
  ⟨b.hearing,fun {_} on => Ballot.above b.strip on b.room b.late b.time⟩

section
variable (b : BallotSpan j o lo hi pivot)
include b
theorem BallotSpan.locate (on : i < j.s.Q) (lower : j.s.compute ≤ k) (upper : k ≤ j.s.process) :
    ∃ date, Rise j o lo hi i k date := by
  have start : heightAt j o i lo < k := by
    have := b.small on
    have q := compute j.s b.room
    omega
  have late := b.after on
  unfold heightAt point at late
  let x := point j o i
  have life : MemberRun j.A x lo hi := b.run on
  obtain ⟨a,c,la,last,call,before,after,_⟩ := sourceAt life
    (Ballot.notCut b.strip on b.time) k 0 (fun _ => ()) (fun _ => ()) (by
      intro g i l change
      obtain ⟨w,act,eq⟩ := PairGrid.active (A:=j.A) g life l change
      exact ⟨w,act,eq,fun _ => (ite_self _).symm⟩)
    start (upper.trans_lt late)
  have warm := b.heated on la.le (call.before.le.trans last) (lower.trans before.ge)
  have changed : j.h x c ≠ j.h x a := by
    intro same
    change ageAt j x c = k+1 at after
    unfold Ballot.ageAt at after before
    rw [same] at after
    omega
  obtain ⟨v,av,vc,sw⟩ := change_between j.ground.regular.right call.before.le changed
  obtain rfl := vc.eq_of_not_lt (fun lt => call.stable v av lt sw)
  obtain ⟨d,hd⟩ := switches_integer j.gridline sw
  subst v
  exact ⟨d,warm.trans call.before,last,sw,⟨a,warm,call,before⟩,after⟩

end
end
end Gacs.Paper.Frontier.WorkBand

namespace Gacs.Paper.Frontier.Cradle.Glass.Harbor
open WorkBand Stage.Pending
noncomputable section

theorem ballotAt {g : Goal} {j : MachineStage g} {o : ℤ} {c T D : Time}
    (p : Range j o c T D) (fund : 3*j.s.high ≤ c) :
    BallotSpan j o (seedAt j.s c) D (j.s.Q/2) :=
  ⟨p.heard fund,fun {_} on => lt_of_le_of_lt le_self_add (p.old _ on)⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Harbor
