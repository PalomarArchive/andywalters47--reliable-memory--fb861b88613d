module

public import Sound23.Clear
public import Sound23.OldTurn
public import Sound23.Sea
public import Sound23.Sundial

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
open Cradle.Glass.Onset (bulk)
variable {g : Goal} {j : MachineStage g} {o x y X : ℤ} {a b c t u v w w₀ d d₀ l s z E E₀ T A o' p q r : Time}
    {i k n m N M K : ℕ}


open Soundings
variable {e : j.New} {R : Soundings.Row j e} {init : j.startBirth}
    {slot : Soundings.Slot R init}


theorem sound_read (f : Soundings.Landing slot b w₀ M a) (long : Deep.Long R) :
    recentRead R := by
  obtain ⟨A,lo,hi,Av,rowA,hotA,young,_,choice⟩ := Inlet.choice init long
  have cohortA := rowA A ⟨le_rfl,le_self_add⟩
  have wide := Debit.broadWidth j
  have big := large j
  have pos := Damage.positive j.s
  have unit := Shoulder.unit j
  have half := Span.wide j
  have next := Stage.passage_room j.s (Assembly.receiver.room g)
  have date := f.boundary
  have left := f.left
  have base := f.room
  unfold length at base
  have far : Far j R.o A := by
    have inside : Dusk.Bulk j.s 1000 := by unfold Dusk.Bulk;omega
    refine far_low cohortA hotA inside ?_
    have top := young 1000 (bulk inside).site
    change posAge j (pitch j R.o 1000) A ≤ _ at top
    omega
  by_contra no
  by_cases blocked : ∀ s, a ≤ s → s+2*j.s.high ≤ b → ¬Clear j R.o s b
  case neg =>
    push Not at blocked
    obtain ⟨s,early,sb,clear⟩ := blocked
    have row := (clear b ⟨le_self_add.trans sb,le_rfl⟩).1.cohort
    have near : b < b+2*halfRead j.s :=
      lt_add_of_pos_right _ (by have := positive j; positivity)
    exact no (clear_read f (afterSea23 init date le_rfl near row Av cohortA) lo hi Av far early sb clear)
  obtain ⟨z,E₀,zb,Eb,bE,old⟩ := oldTurn f no hi Av lo choice blocked
  have post := afterSea23 init date Eb bE old.row Av cohortA
  have pre := f.strips E₀ Eb old.row
  have bt : b ≤ R.z+18*j.s.high := (le_self_add.trans date.le).trans le_self_add
  have hit : j.strike R.o e.a R.T R.x R.z :=
    ⟨R.reachAt,R.start,(le_self_add.trans R.offset).trans le_self_add,R.hit⟩
  have oldNear := old.near
  let t := R.z+18*j.s.high
  obtain ⟨N,Neq⟩ : ∃ N, N = ⌈t+200000*j.s.high+25000000000*j.s.high⌉₊ := ⟨_,rfl⟩
  have Nlo := Nat.le_ceil (t+200000*j.s.high+25000000000*j.s.high)
  have Nhi := Nat.ceil_lt_add_one (a:=t+200000*j.s.high+25000000000*j.s.high) zero_le
  rw [←Neq] at Nlo Nhi
  unfold t at Nlo Nhi
  have NA : (N:Time)+100000000000000000*j.s.high ≤ A := by
    rify at Nhi lo half unit pos ⊢;linarith only [Nhi,lo,half,unit,pos]
  have uN : R.z+18*j.s.high+200000*j.s.high+20000000000*j.s.high ≤ (N:Time) := by
    rify at Nlo pos ⊢;linarith only [Nlo,pos]
  have tN := (le_self_add.trans le_self_add).trans uN
  have near : (N:Time) ≤ E₀+2*halfRead j.s+30000000100*j.s.high := by
    rify at Nhi date bE unit pos ⊢;linarith only [Nhi,date,bE,unit,pos]
  have uE : R.z+18*j.s.high ≤ E₀+3*halfRead j.s := by
    rify at date bE half pos ⊢;linarith only [date,bE,half,pos]
  have wE : w₀+20000000000*j.s.high ≤ E₀ := by
    rify at left date bE half pos ⊢;linarith only [left,date,bE,half,pos]
  obtain ⟨c,zc,cA,got⟩ := post.late_capture (K:=100000000000000000000*j.s.Q) uN NA le_rfl
    cohortA hotA (by
      unfold Pace.block
      unfold halfRead at hi
      push_cast
      have prod := zero_le (a:=(j.s.Q:Time)*j.s.high)
      rify at hi tN pos prod ⊢;nlinarith only [hi,tN,pos,prod])
    (by omega) (zb.trans (bt.trans tN)) old.entry old.anchor (by
      rify at left base hi oldNear next half pos ⊢
      linarith only [left,base,hi,oldNear,next,half,pos])
    (fun _ all => low_after_turn_late (e:=⟨R.o,e.a,R.T⟩) (Shoal.watched R) hit pre
      (slim date bE) wE post Av (Eb.trans bt) uE uN near (le_self_add.trans NA)
      le_rfl hotA all old.why)
  refine no ⟨c,got,?_,cA.trans Av,?_⟩
  · have age := le_add_self.trans base
    rify at age oldNear zc half pos ⊢
    linarith only [age,oldNear,zc,half,pos]
  rify at left base oldNear zc half pos ⊢
  linarith only [left,base,oldNear,zc,half,pos]

#print axioms sound_read
end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
