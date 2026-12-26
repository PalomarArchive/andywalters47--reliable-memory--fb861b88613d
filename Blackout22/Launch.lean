module

public import Blackout22.Cost
public import Blackout22.Slots

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Blackout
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
open Stage.Doom
open Spine Spine.Passage.Chain
variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {a b t v u w h r p q z c l d s E : Time}
    {i k n m : ℕ} {e : j.New}

variable {T : Time}
namespace Prefix
variable (f : Prefix j o c X z x b T q E)
include f

theorem distinct (init : j.startBirth) (start : q ≤ s)
    (room : s+10000000000000000*halfRead j.s ≤ E)
    (one : Record j o s k i u v) (two : Record j o s n m a l)
    (lt : k < n) (eq : code j o X i s u = code j o X m s a) : False := by
  obtain ⟨rfl,same⟩ := code_eq one.event.site two.event.site one.interval two.interval eq
  have span := one.separated two lt
  have late : a+100000000000000*j.s.high ≤ E :=
    (add_le_add_left two.date.2 _).trans (lastSlot j room two.bound)
  have sv : s ≤ v := le_self_add.trans one.early
  apply one.event.gone
  rcases same with inside|block
  · exact (f.prior init inside.1 inside.2 two.event
      ((add_le_add_left start _).trans one.early) span late (two.long sv)).2
  have order := one.event.read.before
  have short : 8*a ≤ 8*v+halfRead j.s := by
    rify at order block ⊢;linarith only [order,block]
  exact (Span.shortPrior init f.dry (f.cq.trans (start.trans sv)) two.event span late short).2

/-- A single exceptional exit in every slot would produce more
distinct labels than the size of their finite range. -/
theorem launch (init : j.startBirth) (start : q ≤ s)
    (room : s+10000000000000000*halfRead j.s ≤ E) :
    ∃ W, s+20000000000*j.s.high ≤ W ∧ W+20000000000000*j.s.high ≤ E ∧
      Vacant j o W (W+20000000000000*j.s.high) := by
  by_contra absent
  have select (k : Fin (2*j.s.Q+1)) : ∃ i u v, Record j o s k.val i u v := by
    have bound : k.val ≤ 2*j.s.Q := Nat.le_of_lt_succ k.isLt
    have hit : ¬Vacant j o (slot j.s s k.val) (slot j.s s k.val+20000000000000*j.s.high) :=
      fun no => absent ⟨_,le_self_add,le_self_add.trans (lastSlot j room bound),no⟩
    obtain ⟨y,u,v,date,event⟩ := not_not.mp hit
    obtain ⟨i,site,rfl⟩ := Cradle.Splice.spot event.here
    exact ⟨i,u,v,bound,date,site,event.called,event.here,event.gone,event.ending,event.doomed⟩
  choose i u v recd using select
  let tag : Fin (2*j.s.Q+1) → Fin (2*j.s.Q) := fun k =>
    ⟨code j o X (i k) s (u k),code_lt j o X (recd k).event.site (recd k).interval⟩
  have inj : Function.Injective tag := by
    intro k n eq
    have codeEq : code j o X (i k) s (u k) = code j o X (i n) s (u n) := congrArg Fin.val eq
    rcases lt_trichotomy k.val n.val with lt|same|gt
    · exact (f.distinct init start room (recd k) (recd n) lt codeEq).elim
    · exact Fin.ext same
    exact (f.distinct init start room (recd n) (recd k) gt codeEq.symm).elim
  have price := Fintype.card_le_of_injective tag inj
  rw [Fintype.card_fin,Fintype.card_fin] at price
  omega

end Prefix

end
end Gacs.Paper.Frontier.Cradle.Glass.Blackout
