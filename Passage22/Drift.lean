module

public import Passage22.Observe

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
variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {a b t v u w h r p q z c l d s E : Time}
    {i k n m : ℕ} {e : j.New}

def hot (j : MachineStage g) (o : ℤ) (a : Time) : Prop :=
  ∀ i < j.s.Q, 10000000000*j.s.Q ≤ Phase.phase j (pitch j o i) a

def launchRow (j : MachineStage g) (o : ℤ) (s : Time) : Prop :=
  ∀ z ∈ Set.Icc s (s+3*j.s.high), cohort j.r j.h o z

structure Entry (j : MachineStage g) (o : ℤ) (d w t s : Time) : Prop
    extends Coast j o d w t s where
  firstRow : launchRow j o s
  low : ¬hot j o s

theorem residentOf (live : belonging j.A o x v) : resident j.r j.h o ⟨x,v⟩ := by
  have mem : (headAt j.r j.h ⟨x,v⟩).kind = .member := live.2
  exact ⟨by rw [mem]; trivial,by rw [mem];decide,sub_eq_iff_eq_add.mp live.1⟩

namespace Entry
variable (f : Entry j o d w t s)
include f

theorem edge (i : ℕ) (on : i < j.s.Q) :
    Stage.edgeAge (100000000000*j.s.Q) (stateRow j.r j.h o s i).age := by
  have cold := f.low
  unfold hot at cold
  push Not at cold
  obtain ⟨k,site,small⟩ := cold
  have first := f.firstRow s ⟨le_rfl,le_self_add⟩
  change min (stateRow j.r j.h o s k).age.val (j.s.U-(stateRow j.r j.h o s k).age.val)
    < 10000000000*j.s.Q at small
  have low : Stage.edgeAge (10000000000*j.s.Q) (stateRow j.r j.h o s k).age := by
    change _ ≤ _ ∨ j.s.U ≤ _ + _
    omega
  have all := Debit.onRow (s:=j.s) (n:=j.s.Q) first.1 site on low (by omega) (by omega)
  change _ ≤ _ ∨ j.s.U ≤ _ + _
  unfold Stage.edgeAge at all
  omega

theorem earlyEdge (begun : s ≤ v) (early : v ≤ s+3*j.s.high) (done : v ≤ t)
    (live : belonging j.A o x v) :
    Stage.edgeAge (100000000000*j.s.Q+8) (atCell j.A ⟨x,v⟩).age := by
  obtain ⟨i,on,rfl⟩ := Cradle.Splice.spot live
  have ws : w ≤ s := le_self_add.trans f.first
  have run : MemberRun j.A (pitch j o i) s v :=
    ⟨j.ground,begun,fun z h => ((f.firstRow z ⟨h.1,h.2.trans early⟩).2 i on).2,
      Break.pitch_guard f.dry (f.warm.trans ws) done i on⟩
  exact j.edge_drift run (n:=3) (by simpa using early) (f.edge i on)

/-- Each genuine read costs at least one quarter of a lower dwell.
Trace live donors, including activations from neighboring members. -/
theorem retreat (n : ℕ) (begun : s ≤ v) (done : v ≤ t)
    (price : v ≤ s+(n:Time)*(j.s.low/4)) (live : belonging j.A o x v) :
    Stage.edgeAge (100000000000*j.s.Q+8+n) (atCell j.A ⟨x,v⟩).age := by
  induction n generalizing x v with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at price
    exact f.earlyEdge begun (price.trans le_self_add) done live
  | succ n ih =>
    by_cases near : v ≤ s+3*j.s.high
    · have edge := f.earlyEdge begun near done live
      unfold Stage.edgeAge at edge ⊢
      omega
    have late := lt_of_not_ge near
    have pos := Damage.positive j.s
    have deep : s+2*j.s.high < v := by
      rify at pos late ⊢
      linarith only [pos,late]
    have ws : w ≤ s := le_self_add.trans f.first
    have dry := f.toStrip.subdry ws done
    obtain ⟨r,rv,sw,eq,vr⟩ := latest dry deep le_rfl (residentOf live)
    have step : s+2*j.s.high < r := by
      rify at late vr ⊢
      linarith only [late,vr]
    have same : atCell j.A ⟨x,v⟩ = atCell j.A ⟨x,r⟩ :=
      congrArg (fun z => (j.cell z).2.core.val) eq
    have current : belonging j.A o x r := by
      simpa only [belonging,Seventeen.member,Fifteen.baseAt,same] using live
    obtain ⟨_,u,_,_,_,_,_,lag,read⟩ := observe dry step rv (residentOf current) sw
    have before : s ≤ u := by
      have short : r < u+j.s.high := read.short
      rify at short step pos ⊢
      linarith only [short,step,pos]
    have count : u ≤ s+(n:Time)*(j.s.low/4) := by
      rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at price
      exact le_of_add_le_add_right (lag.trans (rv.trans price))
    have stop := read.before.le.trans (rv.trans done)
    rw [same]
    rcases Drift.pull f.spent ⟨ws.trans before,stop⟩ read current with
      ⟨old,_,move⟩|⟨dir,old,_,moved⟩
    · exact Stage.stays_edge (ih before stop count old) move
    have edge := ih before stop count old
    change (atCell j.A ⟨Ten.shift x dir j.s.B,u⟩).age = (atCell j.A ⟨x,r⟩).age at moved
    rw [moved] at edge
    unfold Stage.edgeAge at edge ⊢
    omega

theorem edgeWindow (begun : s ≤ v) (done : v ≤ t)
    (early : v ≤ EarlyStrip.margin j (start j.s s)) (live : belonging j.A o x v) :
    Stage.edgeAge (200000000000*j.s.Q) (atCell j.A ⟨x,v⟩).age := by
  have ratio : 2*j.s.high ≤ 3*j.s.low := (limits j.s).2.2.2.2
  have total := mul_le_mul_of_nonneg_left ratio (zero_le : 0 ≤ (j.s.Q:Time))
  have size := Span.wide j
  have pos := Damage.positive j.s
  have price : v ≤ s+((1000000*j.s.Q:ℕ):Time)*(j.s.low/4) := by
    change v ≤ s+100000*halfRead j.s+2820*j.s.high at early
    unfold halfRead at size early
    push_cast
    rify at total size early pos ⊢
    linarith only [total,size,early,pos]
  have bound := f.retreat _ begun done price live
  have width := Debit.broadWidth j
  unfold Stage.edgeAge at bound ⊢
  omega

end Entry

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
