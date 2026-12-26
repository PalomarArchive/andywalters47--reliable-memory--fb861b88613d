module

public import Gacs.Paper.Frontier.DuetStrandFire

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1200000
variable {s : Level} {P : Tower} {n i k : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ}
variable {x o : ℤ} {q t : Time} {d : Bool}
open Splice
variable {b : Bool} {u v₀ w : Time} {r : ℕ}
open Ribbon RS
variable {l : Fin 3} {z : ℕ}
open Gap15 Seventeen.Locus
variable {h : Time}

variable {p₀ : ℕ}

open WorkBand.Cycle.Shelter.Duet
namespace Strand
open SelfOrg Control FirstHue Seventeen

/-- A pass has finished, and this one column stays intact. The
tally may occur before or after the strike that splits the passes. -/
theorem storage (band : Wing.Band j o u v₀ b l)
    (line : Line j o u w b l i) (site : i < j.s.Q)
    (here : t ∈ Set.Icc u w) (lo : Rain.verdict j.s ≤ tickAt j (pitch j o i) t)
    (hi : tickAt j (pitch j o i) t < finishAge j.s) :
    Ballot.Running j.s l (board (a:=a) j o u v₀ l (Ballot.plan j.s l).duration i)
      (tapeAt (a:=a) j o i t) := by
  have cap := fee j.s l a.scale
  have space := (Rain.cost.1 j.s (Stage.Pending.room_of_width j.s a.margins.smallGap)).2.2.2.2 l
  have base := (extent j.s l).1
  have entry := Wing.podium (a:=a) (l:=l) band site (le_refl _)
  have step : bankTime (a:=a) j o u v₀ l i (Ballot.plan j.s l).duration ≤ t := by
    by_contra! bad
    have := entry.2.2.2 _ ⟨here.1,bad⟩
    omega
  apply preserve a j i line site _ _ entry.1.le step here.2
    ((Nat.le_add_right _ _).trans entry.2.2.1.ge)
    (Ballot.Running j.s l (board (a:=a) j o u v₀ l (Ballot.plan j.s l).duration i)) .first
  intro v w start after fin event prev
  have age := entry.2.2.1.ge.trans (minAge (a:=a) line site entry.1.le after (fin.trans here.2) event)
  have high := (ordered a j i line site v t start (event.before.le.trans fin) here.2).trans_lt hi
  rcases lt_or_ge (tickAt j (pitch j o i) v) (Rain.verdict j.s) with early|tallying
  · obtain ⟨m,k,lim,eq⟩ := slotOfAge j.s _ (by omega) early
    obtain ⟨job,old,_,write⟩ := fire a j i line site v w start (fin.trans here.2) event m k lim eq
    rw [write]
    apply Ballot.Running.write _ site job
    · rintro rfl
      omega
    rw [old];exact prev
  obtain ⟨_,old,write⟩ := tally a j i line site v w start (fin.trans here.2) event tallying high
  rw [write]
  apply Ballot.Running.tally
  rw [old];exact prev


end Strand
end
end Gacs.Paper.Frontier.Cradle.Glass

