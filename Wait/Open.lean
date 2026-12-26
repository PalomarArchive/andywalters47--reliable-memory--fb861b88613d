module

public import Wait.Intact

/-! CLAUDE_1, 22 December 2026. §17.5. No inner site can leave a row that is not beside
its cut. So such a row is whole again within a hundred quadrillion dwells, and it opens. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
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
open Cradle.Glass.Onset (fullHeat bulk grid heated)
open Cradle.Glass.Onset (bulk Charge block_zero outside injective)
variable {g : Goal} {j : MachineStage g} {o : ℤ} {a b t v u w r p q z d s E T : Time}
    {i k n m D : ℕ}

theorem Strip.near_drift (f : Strip j o d w E) (inside : Dusk.Bulk j.s i)
    (start : w+6600000000*j.s.high ≤ p) (pq : p ≤ q) (short : q ≤ p+4400000000*j.s.high)
    (stop : p+4400000000*j.s.high ≤ E)
    (here : belonging j.A o (pitch j o i) p) (there : belonging j.A o (pitch j o i) q) :
    Phase.phase j (pitch j o i) p ≤ Phase.phase j (pitch j o i) q+270000000000000 := by
  obtain ⟨m,lo,hi,dir,rfl⟩ := (bulk inside).position
  obtain ⟨c,eq⟩ := exists_add_of_le (le_add_self.trans start)
  rw [add_comm] at eq
  subst eq
  have wc : w ≤ c := le_of_add_le_add_right start
  have date : c+6600000000*j.s.high+4400000000*j.s.high = c+11000000000*j.s.high := by ring
  have := f.wander wc date stop dir 0 lo hi lo hi le_rfl le_rfl
    le_rfl le_self_add pq (by simpa using short) here there
  omega

/-- Phases drift slowly, whether or not the site stays a member in between. -/
theorem Strip.drift (f : Strip j o d w E) (inside : Dusk.Bulk j.s i) (n : ℕ) : ∀ {p q : Time},
    w+6600000000*j.s.high ≤ p → p ≤ q → q ≤ p+(n:Time)*(200000000*j.s.high)+4400000000*j.s.high →
    q+4400000000*j.s.high ≤ E →
    belonging j.A o (pitch j o i) p → belonging j.A o (pitch j o i) q →
    Phase.phase j (pitch j o i) p ≤ Phase.phase j (pitch j o i) q+(n+1)*270000000000000 := by
  have pos := Damage.positive j.s
  induction n with
  | zero =>
    intro p q start pq near stop here there
    have := f.near_drift inside start pq (by simpa using near) ((add_le_add_left pq _).trans stop)
      here there
    omega
  | succ n ih =>
    intro p q start pq near stop here there
    rcases le_total q (p+4400000000*j.s.high) with short|long
    · have := f.near_drift inside start pq short ((add_le_add_left pq _).trans stop) here there
      omega
    obtain ⟨m,lo,hi,dir,eq⟩ := (bulk inside).position
    obtain ⟨x,_,px,xp,mem⟩ := Phase.Flank.later (f.flank lo hi dir) (k:=m)
      (by unfold Stage.around; omega) (v:=p+200000000*j.s.high)
      (((le_self_add.trans start)).trans le_self_add) (by
        rify at long stop pos ⊢; linarith only [long,stop,pos])
    have mem' : belonging j.A o (pitch j o i) x := by rw [eq]; exact mem
    have px' : p ≤ x := le_self_add.trans px
    have xq : x ≤ q := by rify at xp long pos ⊢; linarith only [xp,long,pos]
    have one := f.near_drift inside start px' (by
      rify at xp pos ⊢; linarith only [xp,pos]) ((add_le_add_left pq _).trans stop) here mem'
    have two := ih (start.trans px') xq (by
      push_cast at near
      rify at near px pos ⊢; linarith only [near,px,pos]) stop mem' there
    omega

/-- At one date and a little later, every inner member is at phase D or more. -/
structure Still (j : MachineStage g) (o : ℤ) (d w E u : Time) (D : ℕ) : Prop
    extends Strip j o d w E where
  early : w+20000000000*j.s.high ≤ u
  deep : ∀ i, Dusk.Bulk j.s i → ∀ s ∈ Set.Icc u (u+4000000000*j.s.high),
    belonging j.A o (pitch j o i) s → D ≤ Phase.phase j (pitch j o i) s
  size : 1000000000000000000000000 ≤ D
  room : u+200000000000000000*j.s.high ≤ E

namespace Still
variable (f : Still j o d w E u D)
include f

theorem deep_at (inside : Dusk.Bulk j.s i) (uq : u ≤ q) (qu : q ≤ u+190000000000000000*j.s.high)
    (here : belonging j.A o (pitch j o i) q) :
    D ≤ Phase.phase j (pitch j o i) q+300000000000000000000000 := by
  have pos := Damage.positive j.s
  have room := f.room
  have early := f.early
  obtain ⟨m,lo,hi,dir,eq⟩ := (bulk inside).position
  obtain ⟨x,_,ux,xu,mem⟩ := Phase.Flank.later (f.flank lo hi dir) (k:=m)
    (by unfold Stage.around; omega) (v:=u) (le_self_add.trans f.early) (le_self_add.trans f.room)
  have mem' : belonging j.A o (pitch j o i) x := by rw [eq]; exact mem
  rcases le_total q x with before|after
  · exact (f.deep i inside q ⟨uq,before.trans xu⟩ here).trans (Nat.le_add_right _ _)
  have one := f.deep i inside x ⟨ux,xu⟩ mem'
  have two := f.drift inside 1000000000 (p:=x) (q:=q) (by
      rify at early ux pos ⊢; linarith only [early,ux,pos]) after (by
      push_cast; rify at qu ux pos ⊢; linarith only [qu,ux,pos]) (by
      rify at qu room pos ⊢; linarith only [qu,room,pos]) mem' here
  omega

theorem charge (le : k ≤ 5000) (hit : ExitIn j o (Span.slot j.s u k)) :
    ∃ n s t, Charge j o u k n s t := by
  obtain ⟨y,s,t,date,event⟩ := hit
  obtain ⟨n,site,rfl⟩ := Cradle.Splice.spot event.here
  have wide := Debit.broadWidth j
  refine ⟨n,s,t,⟨by omega,date,site,event.called,event.here,event.gone,event.ending,event.doomed⟩,le,?_⟩
  intro inside
  have first : u ≤ s := le_self_add.trans (le_self_add.trans date.1)
  have last : s ≤ u+30000000000000000*j.s.high+3014000000000*j.s.high :=
    date.2.trans (add_le_add_left (Onset.limit j le) _)
  have deep := f.deep_at inside first (by
    have pos := Damage.positive j.s
    rify at last pos ⊢; linarith only [last,pos]) event.here
  have size := f.size
  have endAt : posAge j (pitch j o n) s = j.s.U-1 := event.ending.1
  change D ≤ min (posAge j (pitch j o n) s) (j.s.U-posAge j (pitch j o n) s)+_ at deep
  omega

theorem distinct (one : Charge j o u k n s t) (two : Charge j o u m n r v)
    (lt : k < m) : False := by
  have last : r ≤ u+30000000000000000*j.s.high+3014000000000*j.s.high :=
    two.date.2.trans (add_le_add_left (Onset.limit j two.cap) _)
  have done : r+100000000000000*j.s.high ≤ E := by
    have room := f.room
    have pos := Damage.positive j.s
    rify at last room pos ⊢
    linarith only [last,room,pos]
  have past : u ≤ t := le_self_add.trans one.toRecord.early
  have warm := f.warm.trans (le_self_add.trans (f.early.trans past))
  have short := one.toRecord.close two.toRecord ((block_zero j one.cap).trans (block_zero j two.cap).symm)
  exact one.event.gone (Span.shortPrior f.init f.dry warm two.event
    (one.toRecord.separated two.toRecord lt) done short).2

theorem window : ∃ W, u ≤ W ∧ W ≤ u+30000000000000000*j.s.high ∧ ¬ExitIn j o W := by
  by_contra absent
  have select (k : Fin 5001) : ∃ n s t, Charge j o u k.val n s t := by
    have small : k.val ≤ 5000 := Nat.le_of_lt_succ k.isLt
    apply f.charge small
    by_contra no
    exact absent ⟨_,le_self_add.trans le_self_add,Onset.limit j small,no⟩
  choose n s t recd using select
  let tag : Fin 5001 → Fin 5000 := fun k =>
    ⟨Span.label j.s (n k),outside (recd k).event.site (recd k).edge⟩
  have inj : Function.Injective tag := by
    intro k m eq
    have same : Span.label j.s (n k) = Span.label j.s (n m) := congrArg Fin.val eq
    have ident := injective (recd k).event.site (recd m).event.site (recd k).edge (recd m).edge same
    have one := recd k
    rw [ident] at one
    rcases lt_trichotomy k.val m.val with lt|tie|gt
    · exact (f.distinct one (recd m) lt).elim
    · exact Fin.ext tie
    exact (f.distinct (recd m) one gt).elim
  have impossible := Fintype.card_le_of_injective tag inj
  rw [Fintype.card_fin,Fintype.card_fin] at impossible
  omega

theorem held : ∃ r, u ≤ r ∧ r+900000000001*j.s.high ≤ u+100000000000000000*j.s.high ∧
    ∀ z ∈ Set.Icc r (r+900000000001*j.s.high), cohort j.r j.h o z := by
  obtain ⟨W,lo,hi,no⟩ := f.window
  have start : w ≤ W := le_self_add.trans (f.early.trans lo)
  have warm := f.toStrip.warm.trans start
  have pos := Damage.positive j.s
  have horizon : W+3014000000000*j.s.high ≤ E := by
    have stop := f.room
    rify at pos hi stop ⊢
    linarith only [pos,hi,stop]
  have band : PaidBand (g:=g) j o W E :=
    ⟨(Damage.checked_from f.dry).later warm,f.row,Span.floor warm,
      fun _ date => f.spent _ ⟨start.trans date.1,date.2⟩,horizon,
      fun _ date _ mem => paid_if_no_exit no date mem⟩
  obtain ⟨r,left,right,row⟩ := band.patientCohort
  have rt : r ≤ W+3000000000000*j.s.high := le_self_add.trans right
  refine ⟨r,lo.trans (le_self_add.trans left),?_,row⟩
  rify at pos hi rt ⊢
  linarith only [pos,hi,rt]

/-- The row that comes back is of one period. -/
theorem single (uz : u ≤ z) (zu : z ≤ u+190000000000000000*j.s.high)
    (row : cohort j.r j.h o z) : members j.r j.h o z := by
  have width := Debit.broadWidth j
  have size := f.size
  refine ⟨row.1,⟨row.1.1,?_⟩,row.2⟩
  intro p on
  change p+1 < j.s.Q at on
  rcases (row.1.1.2 p on).2.2.1 with agree|cut
  · exact agree.1
  exfalso
  have cross : straddle (s:=j.s) (stateRow j.r j.h o z p) (stateRow j.r j.h o z (p+1)) := cut.crossing
  have atP : Stage.edgeAge (s:=j.s) 2 (stateRow j.r j.h o z p).age := by
    unfold straddle cutPair at cross
    unfold Stage.edgeAge
    omega
  obtain ⟨k,near,l,r⟩ := Dusk.near j (i:=p) (by omega)
  have good := f.deep_at near uz zu (Sprout.stamped row (bulk near).site)
  have paid := Debit.onRow (s:=j.s) (n:=2200) row.1 (i:=p) (by omega)
    (k:=k) (Nat.lt_of_le_of_lt (Nat.le_add_right _ 1000) near.2.1) atP l r
  change D ≤ min (stateRow j.r j.h o z k).age.val (j.s.U-(stateRow j.r j.h o z k).age.val)+_ at good
  unfold Stage.edgeAge at paid
  omega

end Still

/-- If no row opens after u₀, then at every date of the window some inner member is
within four thousand widths of its cut. -/
theorem Still.no_dim {e : j.Pending} (f : Still j e.y d w E u D)
    (far : 4001*j.s.Q ≤ D) (lo : a+j.s.high ≤ u)
    (hi : u+100000000000000000*j.s.high ≤ windowEnd j.s a) : ¬e.dim a := by
  intro h
  have pos := Damage.positive j.s
  have wide := Debit.broadWidth j
  obtain ⟨r,ur,done,row⟩ := f.held
  have full (t : Time) (h : t ∈ Set.Icc r (r+900000000001*j.s.high)) :
      members j.r j.h e.y t := by
    refine f.single (ur.trans h.1) ?_ (row t h)
    have := h.2
    rify at this done pos ⊢; linarith only [this,done,pos]
  obtain ⟨k,inside,_,_⟩ := Dusk.near j (i:=1000) (by omega)
  refine h.2.2.2.1 ⟨r,k,lo.trans ur,le_self_add.trans (done.trans hi),?_⟩
  refine ⟨by have := inside.1; omega,by have := inside.2.1; omega,?_,?_,?_⟩
  · refine le_trans (add_le_add le_rfl ?_) (done.trans hi)
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  · intro t date before
    refine full t ⟨date.1,before.le.trans (add_le_add le_rfl ?_)⟩
    change 2*j.s.high ≤ _
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  intro t date
  have mem := full t ⟨date.1,date.2.trans (add_le_add le_rfl (by
    nth_rewrite 1 [← one_mul j.s.high]
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le))⟩
  have good := f.deep_at inside (ur.trans date.1) (by
    have := date.2
    rify at this done pos ⊢; linarith only [this,done,pos]) (Sprout.stamped mem.cohort (bulk inside).site)
  change D ≤ min (stateRow j.r j.h e.y t k).age.val (j.s.U-(stateRow j.r j.h e.y t k).age.val)+_ at good
  unfold Stage.openAge
  have top : (stateRow j.r j.h e.y t k).age.val < j.s.U := Fin.isLt _
  omega

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust

#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.Still.no_dim
