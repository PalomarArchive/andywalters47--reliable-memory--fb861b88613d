module

public import Estuary23.BallotPeriod

/-! The jobs argument through the Process boundary, without a later high-clock premise. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading.Serving
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Live.Recover
open scoped Classical Template.Eval
noncomputable section
open Fourteen Fifteen Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

theorem fullDeckAtVote (b : BallotSpan j o lo hi pivot) : Deck j o lo hi pivot j.s.compute := by
  refine ⟨b.strip,b.room,b.time,?_,fun {_ _} => b.heated⟩
  intro i on
  have x := b.small on
  have y := compute j.s b.room
  have := (stages j.s).1
  omega

end
end Gacs.Paper.Frontier.WorkBand.Loading.Serving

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

namespace Loading
open Systematic
namespace Recheck
variable {v : Live.Visit} {d y : ℕ} {H : Warp.Index} {f : Systematic.Action}

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
open Caller.Field
open Caller.Field (moment atPitch clockAt)
variable (b : BallotSpan j o lo hi pivot) (on : i < j.s.Q)
include b on

theorem crossAtVote (left : j.s.compute ≤ d) (right : d ≤ j.s.process) :
    Arrived a j o lo hi i d (moment a j o lo hi i d) := by
  have low : heightAt j o i lo < d-1 := by
    have := b.small on
    have := compute j.s b.room
    omega
  have high := b.after on
  unfold heightAt point at high
  have days : lo ≤ hi := le_self_add.trans b.time
  have cut : Caller.directed a j i (d-1) (fun _ => ()) (fun _ => ()) :=
    fun _ _ _ _ _ => by simp
  obtain ⟨q,v,edge,_⟩ := Caller.pick a j b.strip b.time le_rfl le_rfl days on cut low (by omega)
  have z : d-1+1 = d := by omega
  have f : ∃ v, Arrived a j o lo hi i d v :=
    ⟨v,⟨(edge.below.trans edge.call.before).le,edge.bound⟩,edge.new.trans z,
      q,edge.below,edge.call,congrArg Nat.succ edge.old |>.trans z⟩
  rw [Caller.Field.moment,dite_eq_left f]; exact f.choose_spec
end Recheck
end Loading

end
end Gacs.Paper.Frontier.WorkBand

namespace Gacs.Paper.Frontier.WorkBand.Loading.Adj
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section
open Fourteen Fifteen Stage Stage.Ballot

theorem entryMarginAtVote {D : Design} {δ : ℝ} {j : Stage D δ} {o : ℤ}
    {lo hi : Time} {pivot : ℕ} (b : BallotSpan j o lo hi pivot) (r : Fin 3) (d : Bool) :
    ∀ i < j.s.Q, heightAt j o i lo + 7000 < slotStart j.s r d := by
  intro i on
  have small := (stages j.s).1
  have warm := compute j.s b.room
  have e := b.small on
  exact lt_of_lt_of_le (by omega) (slotLate j.s r d)

end
end Gacs.Paper.Frontier.WorkBand.Loading.Adj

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

namespace Loading
open Systematic
variable {c : Live.Visit} {d k h : ℕ}

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
open Caller.Field
variable (b : BallotSpan j o lo hi pivot) (on : i < j.s.Q)
include b on
theorem heldAtVote {side value : Bool} (door : atDoor j o lo hi i side value) :
    Adj.held j o lo hi side i value := by
  obtain ⟨d,range,arrive,read⟩ := door
  intro u visit late
  have same : (Caller.bank a.frame j.n (atPitch a j o u i)).latch =
      (Caller.bank a.frame j.n (atPitch a j o d i)).latch := by
    rcases le_total d u with h|h
    · exact still a j b.toReceiverSpan on range.1 h visit.2 (by omega)
    exact (still a j b.toReceiverSpan on visit.1 h range.2 late).symm
  exact (congrArg (fun l : Latch => (l.port side).adj) same).trans read

theorem atCopyAtVote (r : Fin 3) (side value : Bool) (door : atDoors j o lo hi side value) :
    receivesAt j o lo hi i r side value := by
  intro u t lu endAt act age _
  have up : u ≤ hi := act.before.le.trans endAt
  rw [endEq] at age
  obtain ⟨h₀,h₁,h₂⟩ := Adj.locations (s:=j.s)
  have tags : Adj.trio j.s.Q (Adj.heldLate j o lo hi side) value := by
    obtain ⟨l,c,q,left,mid,right,val⟩ := door
    exact ⟨l,c,q,fun t d h => heldAtVote a j b h₀ left t d (le_self_add.trans h),
      fun t d h => heldAtVote a j b h₁ mid t d (le_self_add.trans h),
      fun t d h => heldAtVote a j b h₂ right t d (le_self_add.trans h),val⟩
  have early : Adj.Early j o lo := by
    intro i on
    have small := (stages j.s).1
    have warm := compute j.s b.room
    have e := b.small on
    omega
  have row := Adj.votedRow a j (b.passage 0) early tags
  apply Adj.doors a j (b.passage r) (Adj.entryMarginAtVote b r side) _ i on u ⟨lu.le,up⟩ age
  exact ⟨value,value,value,row _ h₀,row _ h₁,row _ h₂,by cases value <;> rfl⟩

end Loading

end
end Gacs.Paper.Frontier.WorkBand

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


namespace Cycle
open Caller.Field Loading Loading.Post
open Live.Parity.Height

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
    (b : BallotSpan j o lo hi pivot)

include b

theorem actualDoorAtVote (d : Bool) :
    atDoors j o lo hi d ((atMachine a j o lo hi).adjacent d) := by
  have tagReady (k : ℕ) (ok : k < j.s.Q) :
      atDoor j o lo hi k d (siteTag a j o lo hi d k) := by
    have arrive := Recheck.crossAtVote a j b ok (d:=j.s.compute+1) le_self_add (stages j.s).2.2.1
    exact ⟨_,arrive.date,arrive.atAge,rfl⟩
  obtain ⟨s₀,s₁,s₂⟩ := Adj.locations (s:=j.s)
  exact ⟨_,_,_,tagReady _ s₀,tagReady _ s₁,tagReady _ s₂,rfl⟩

end Cycle

end
end Gacs.Paper.Frontier.WorkBand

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


namespace Cycle
open Stage.Pending Loading


open Caller.Field Loading
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)

theorem useJobAtVote (b : BallotSpan j o lo hi pivot) (run : jobsAt a j o lo hi r) :
    Feeds j o lo hi r (atMachine a j o lo hi) := by
  have bound : (links j).base+3*(links j).word < j.s.Q :=
    (cost (sized a) j.n (atMachine a j o lo hi)).1
  have fee := (b.period r).earlyStartAtVote
  apply inletAt a j (b.passage r) fee (dressed a j (b.passage r) fee (by omega) (feedJob a j run)
    ((b.passage r).painted (ink_on a j)) fun d => atCopyAtVote a j b (ink_on a j) r d _ (actualDoorAtVote a j b d))
  intro d i hit
  exact atCopyAtVote a j b (by omega : i < j.s.Q) r d _ (actualDoorAtVote a j b d)

end Cycle

end
end Gacs.Paper.Frontier.WorkBand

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


namespace Cycle
open Stage.Pending Loading


open Live.Parity.Height Live.Recover
open scoped Control
variable {installed : Literal (Receiver.plan 305) 128} {g : Goal} {K : ℕ}
    (a : Assembly.Sized g K installed) {δ : ℝ} (j : Stage a.design δ)
    (b : BallotSpan j o lo hi pivot)

namespace Legal
variable {d : ℕ} {c : ℕ → ℕ → Time} {h : Fin 6} {u' : Fin 3}

variable (obs : Serving.Dates j o lo hi c)
include b obs

theorem fromEntryAtVote (y : Fin 3) :
    Ribbon.readBand (a.headerWidth j.n) (sourceRail y) (Serving.snap j o c (enter j.s)) =
    Ribbon.readBand (a.headerWidth j.n) (sourceRail y) (Serving.snap j o c j.s.compute) := by
  have early : enter j.s < j.s.process := by
    have := (interval j.s 0 b.room).2.2.1
    simp only [resetAge,Wave.origin,Fin.val_zero,zero_mul,add_zero] at this
    unfold enter;omega
  apply Ribbon.shifted (s:=j.s)
  refine wordHeld a j (Serving.fullDeckAtVote b) obs (sourceFit y) le_rfl early.le (Nat.le_add_right _ _) ?_
  intro i site lane
  refine heldAt a j (Serving.fullDeckAtVote b) site (Or.inl (railLow (sourceFit y) lane)) le_rfl early ?_
  intro d l u
  exact setsOfSilent (entrySilent _ _ l u (by
    have := smallRail y lane
    omega))

theorem priorAtVote (r y : Fin 3) :
    Ribbon.readBand (a.headerWidth j.n) (sourceRail y)
        (Serving.snap j o c (jobBegin j.s r y)) =
      Ribbon.readBand (a.headerWidth j.n) (sourceRail y) (Serving.snap j o c j.s.compute) := by
  have order := beforeReader j.s r y b.room
  have upper := (slotWindow a j (Serving.fullDeckAtVote b) r y).stop
  have endAt := lt_of_le_of_lt (Nat.le_add_right _ _) upper
  have left : j.s.compute ≤ Warp.ready (localVisit j.s 0) := Nat.le_add_right _ _
  have slot : Serving.Deck j o lo hi pivot (enter j.s) :=
    ⟨b.strip,b.room,b.time,fun {_} on => ((Serving.fullDeckAtVote b).small on).trans_le (Nat.le_add_right _ _),
      fun {_ _} on l h done => b.heated on l h ((Nat.le_add_right _ _).trans done)⟩
  have slice : Serving.Bounded j o lo hi c (enter j.s) (Warp.ready (localVisit j.s 0)) := by
    have later := dates j.s 0 b.room
    constructor
    intro i on u lo hi
    apply obs.cut i on
    · exact (Nat.le_add_right _ _).trans lo
    exact hi.trans (later.2.2.1.le.trans ((Nat.le_add_right _ _).trans later.2.2.2.le))
  refine Eq.trans ?_ ((afterLegalize a j slot slice y).trans (fromEntryAtVote a j b obs y))
  apply Ribbon.shifted (s:=j.s)
  refine wordHeld a j (Serving.fullDeckAtVote b) obs (sourceFit y) left endAt.le order ?_
  intro i site lane
  refine heldAt a j (Serving.fullDeckAtVote b) site (Or.inl (railLow (sourceFit y) lane)) left endAt ?_
  exact fun _ l _ => setsOfSilent (stableAfter a j site (smallRail y lane) l)

end Legal
end Cycle

end
end Gacs.Paper.Frontier.WorkBand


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


namespace Cycle
open Stage.Pending Loading


open Live.Recover
open scoped Control
open Caller.Field
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
    (b : BallotSpan j o lo hi pivot)

include b

theorem machineDatesAtVote : Serving.Dates j o lo hi (moment a j o lo hi) :=
  ⟨fun _ site _ below within =>
    let z := Recheck.crossAtVote a j b site below within
    ⟨z.date,z.atAge,z.rose⟩⟩

theorem suppliedSlotAtVote (r : Fin 3) : jobsAt a j o lo hi r := by
  intro y
  have dates := machineDatesAtVote a j b
  have lower := (jobSpan a j r y).1
  have upper := (jobDates a j b.room r y).2.2
  refine ⟨Serving.trace j o (moment a j o lo hi) (jobBegin j.s r y),0,?_,
    playsAt a j (Serving.fullDeckAtVote b) dates r y lower upper,fun i _ => atSend a j (Serving.fullDeckAtVote b) dates r y i lower upper⟩
  unfold tied
  rw [Serving.trace,Nat.mul_zero,Nat.add_zero, Legal.priorAtVote a j b dates r y]
  apply tiedRaw.represented
  intro i lane bit
  have on := Post.fits a.scale bit
  rw [Serving.snap,ite_eq_left (railOwned y lane),rawAt,ite_eq_left on]
  rfl

theorem actualFeedsAtVote : Two j o lo hi (atMachine a j o lo hi) :=
  ⟨fun l _ _ => .inl (useJobAtVote a j b (suppliedSlotAtVote a j b l)),fun _ => rfl⟩

end Cycle

end
end Gacs.Paper.Frontier.WorkBand
