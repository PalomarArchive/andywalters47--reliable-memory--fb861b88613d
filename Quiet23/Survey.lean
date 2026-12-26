module

public import Quiet23.Rim

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Quiet23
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

open Stage.RecoveryWindow Spread Impact

/-- A surviving owner and one final member rule out any advanced
stock on a recently clear band beyond the last owner. -/
theorem noLate (terminal : belonging j.A o X t) (owner : LastOwner (g:=g) j o x b t)
    (dry : rim j o d E) (cap : m ≤ 30000000*j.s.Q)
    (early : b+1202*halfRead j.s ≤ v) (start : d+10*j.s.high+1202*halfRead j.s ≤ v)
    (inside : v ≤ E) (done : v ≤ t)
    (base : Twelve.colony y (atCell j.A ⟨y,v⟩).toHead = o)
    (old : Mature (atCell j.A ⟨y,v⟩) m) : False := by
  have last := owner
  let M := (j.s.Q:Time)*j.s.high
  have high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have qsize := (stages j.s).1
  have wide : 3*j.s.high ≤ M :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 3 ≤ j.s.Q by omega)) zero_le
  change b+1202*M ≤ v at early
  obtain ⟨a,aa⟩ := exists_add_of_le (show 1190*M ≤ v by
    rify at early high wide ⊢;linarith only [early,high,wide,NNReal.coe_nonneg b])
  let w := a+2*j.s.high
  let u := w+600*M
  have floor : 2*j.s.high ≤ a := by
    rify at early high wide aa ⊢;linarith only [early,high,wide,aa,NNReal.coe_nonneg b]
  have span : v ≤ a+reachSpan j.s := by
    unfold reachSpan
    rw [mul_assoc]
    change v ≤ a+10000000*M
    rify at aa high wide ⊢;linarith only [aa,high,wide]
  have bw : b < w := by
    unfold w
    rify at aa early wide high ⊢;linarith only [aa,early,wide,high]
  have sw : a+j.s.high < w := by
    unfold w
    rify at high ⊢;linarith only [high]
  have pay : u+oldLag j.s j.s.Q ≤ v := by
    have eq : oldLag j.s j.s.Q = 533*M := by unfold oldLag M;ring
    rw [eq]
    unfold u w
    rify at wide high aa ⊢;linarith only [wide,high,aa]
  have endAt : w ≤ t := le_self_add.trans ((le_self_add.trans pay).trans done)

  have scan : PaidRow (g:=g) j o a v := by
    have da : d+10*j.s.high ≤ a := by
      change d+10*j.s.high+1202*M ≤ v at start
      rify at start aa high wide ⊢
      linarith only [start,aa,high,wide]
    exact (coverage dry).paid da inside floor span
  have cost : Mature (atCell j.A ⟨y,v⟩) (30000000*j.s.Q) :=
    ⟨old.live,old.former,old.age.trans (Nat.add_le_add_left cap _)⟩
  have gap (X : ℤ) (q : Time) (lo : w ≤ q) (hi : q ≤ w+600*(j.s.Q:Time)*j.s.high)
      (active : belonging j.A o X q) : False := by
    rw [mul_assoc] at hi
    exact Reach.excludes j scan base cost (sw.trans_le lo) active
      ((add_le_add_left hi _).trans pay)
  obtain ⟨Y,n,st,finish,act⟩ := firstFrom terminal endAt (.inr gap)
  exact (bw.trans_le st).not_ge (last.2.2 Y n finish act)


open Home (PaidAt exceptional to_mid middle spread)
variable {T L jump : Time}

/-- An unpaid exit in each of three trials would lose one of the two exit sites twice.
Use the real read times, including the time to complete the first write. -/
theorem paidTrial (init : j.startBirth) (dry : rim j o d T)
    (start : d+10*j.s.high ≤ w) (gap : L+j.s.high ≤ jump)
    (room : jump+jump+L ≤ 200000000000000*j.s.high) (done : w+(jump+jump)+L ≤ T) :
    ∃ a ∈ Set.Icc w (w+(jump+jump)), PaidAt j o a (a+L) := by
  by_cases first : PaidAt j o w (w+L)
  · exact ⟨w,⟨le_rfl,le_self_add⟩,first⟩
  by_cases second : PaidAt j o (w+jump) (w+jump+L)
  · exact ⟨w+jump,⟨le_self_add,add_le_add_right le_self_add _⟩,second⟩
  refine ⟨w+(jump+jump),⟨le_self_add,le_rfl⟩,?_⟩
  by_contra third
  obtain ⟨x₁,s₁,t₁,h₁,e₁⟩ := exceptional first
  obtain ⟨x₂,s₂,t₂,h₂,e₂⟩ := exceptional second
  obtain ⟨x₃,s₃,t₃,h₃,e₃⟩ := exceptional third
  have lo₂ := h₂.1
  have lo₃ := h₃.1
  have hi₁ := h₁.2
  have hi₂ := h₂.2
  have hi₃ := h₃.2
  have out₁ := e₁.after
  have out₂ := e₂.after
  have ut := h₁.1.trans e₁.before.le
  refine Centre.thrice init e₁ e₂ e₃ ?_ ?_ ?_
    (guardPitch dry (start.trans ut) (hi₃.trans done))
  · rify at hi₁ out₁ lo₂ gap ⊢;linarith only [hi₁,out₁,lo₂,gap]
  · rify at hi₂ out₂ lo₃ gap ⊢;linarith only [hi₂,out₂,lo₃,gap]
  rify at hi₃ ut room ⊢;linarith only [hi₃,ut,room]
open Spine Spine.Passage

/-- A single terminal member supplies observations in every sector at
dates after the small search interval. -/
theorem observe (init : j.startBirth) (dry : rim j o d T)
    (warm : d+10*j.s.high ≤ r) (spent : Spent (g:=g) j o r T)
    (terminal : belonging j.A o x T)
    (long : r+11000000000*halfRead j.s ≤ T) :
    Sightings j o (r+12000000000000*j.s.high) T := by
  have area := (coverage dry).later warm
  have floor := Span.floor warm
  obtain ⟨t,y,rt,top,mid,hit⟩ := to_mid area floor spent terminal long
  have pos := Damage.positive j.s
  have wide := Span.wide j
  have fit : 135000000000000*j.s.high ≤ t := by
    rify at rt pos wide ⊢;linarith only [rt,pos,wide,NNReal.coe_nonneg r]
  obtain ⟨w,eq⟩ := exists_add_of_le fit
  rw [add_comm] at eq
  have rw' : r+12000000000000*j.s.high+5000000000*halfRead j.s ≤ w := by
    rify at rt eq pos wide ⊢;linarith only [rt,eq,pos,wide]
  have rw : r ≤ w := le_self_add.trans (le_self_add.trans rw')
  have short : w+(45000000000000*j.s.high+45000000000000*j.s.high)+40000000000000*j.s.high ≤ t := by
    rify at pos eq ⊢;linarith only [pos,eq]
  obtain ⟨a,⟨wa,late⟩,paid⟩ := paidTrial (L:=40000000000000*j.s.high) (jump:=45000000000000*j.s.high) init dry (warm.trans rw)
    (by rify at pos ⊢;linarith only [pos]) (by rify at pos ⊢;linarith only [pos]) (short.trans top)
  obtain ⟨u,au,ut,seen⟩ := middle area floor spent (rw.trans wa) top
    ((add_le_add_left late _).trans short) (eq.le.trans (add_le_add_left wa _)) paid mid hit
  exact spread area floor spent le_self_add (rw'.trans (wa.trans au)) (ut.trans top) seen

/-- The earlier terminal band starts at r or four trillion dwells later.
The last switch of a paid cohort has the entire required preceding row. -/
theorem choose (init : j.startBirth) (dry : rim j o d T)
    (warm : d+10*j.s.high ≤ r) (spent : Spent (g:=g) j o r T)
    (seen : Sightings j o (r+12000000000000*j.s.high) T)
    (long : r+11000000000*halfRead j.s ≤ T) :
    ∃ h ∈ Set.Icc r (r+12000000000000*j.s.high), candidate j.r j.h o h ∧
      ∀ v ∈ Set.Icc (h-900000000000*j.s.high) h, cohort j.r j.h o v := by
  have pos := Damage.positive j.s
  have wide := Span.wide j
  have top : r+12000000000000*j.s.high ≤ T := by
    rify at long pos wide ⊢;linarith only [long,pos,wide]
  have done : r+(4000000000000*j.s.high+4000000000000*j.s.high)+3014000000000*j.s.high ≤ T := by
    apply le_trans _ top
    rify at pos ⊢;linarith only [pos]
  obtain ⟨a,⟨ra,late⟩,paid⟩ := paidTrial (L:=3014000000000*j.s.high) (jump:=4000000000000*j.s.high) init dry warm
    (by rify at pos ⊢;linarith only [pos]) (by rify at pos ⊢;linarith only [pos]) done
  have cost : a+3014000000000*j.s.high ≤ r+12000000000000*j.s.high := by
    rify at late pos ⊢;linarith only [late,pos]
  have band : Chain.SightBand (g:=g) j o a T := by
    refine ⟨(coverage dry).later (warm.trans ra),?_,Span.floor (warm.trans ra),
      fun _ date => spent _ ⟨ra.trans date.1,date.2⟩,cost.trans top,paid⟩
    intro k on D side
    obtain ⟨t,date,mem⟩ := seen k on D side
    exact ⟨t,⟨cost.trans date.1,date.2⟩,mem⟩
  obtain ⟨u,au,stop,row⟩ := band.patientCohort
  let v := u+900000000001*j.s.high
  have av : v ≤ r+12000000000000*j.s.high :=
    stop.trans ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans cost)
  have reserve := reserveHere dry (t:=v) (by
    unfold v
    rify at warm ra au pos ⊢;linarith only [warm,ra,au,pos]) (av.trans top)
  obtain ⟨h,hv,near,hit⟩ :=
    Nineteen.cohort.latest (M:=j.M) (row v ⟨le_self_add,le_rfl⟩)
      j.ground.regular rfl rfl rfl j.ground.tests reserve
  have low : u+900000000000*j.s.high ≤ h := by
    unfold v at near
    rify at near ⊢;linarith only [near]
  refine ⟨h,⟨ra.trans (le_self_add.trans (au.trans (le_self_add.trans low))),hv.trans av⟩,hit,?_⟩
  intro y range
  have start : u ≤ h-900000000000*j.s.high := le_tsub_of_add_le_right low
  exact row y ⟨start.trans range.1,range.2.trans hv⟩

/-- All earlier slots at a dry sender, from an actual member on the last row.
No flag is needed for the observation estimate once the slot dates are given. -/
theorem slot {g : Goal} {j : MachineStage g} {o X x : ℤ} {d b T r : Time}
    (init : j.startBirth) (dry : rim j o d T)
    (terminal : belonging j.A o x T) (owner : LastOwner (g:=g) j o X b T)
    (start : d+10*j.s.high+1202*halfRead j.s ≤ r) (early : b+1202*halfRead j.s ≤ r)
    (long : r+11000000000*halfRead j.s ≤ T) :
    ∃ h ∈ Set.Icc r (r+12000000000000*j.s.high), candidate j.r j.h o h ∧
      ∀ v ∈ Set.Icc (h-900000000000*j.s.high) h, cohort j.r j.h o v := by
  have warm := le_self_add.trans start
  have spent : Spent (g:=g) j o r T := by
    intro t date y base old
    exact noLate terminal owner dry (m:=15000000*j.s.Q) (by omega)
      (early.trans date.1) (start.trans date.1) date.2 date.2 base old
  exact choose init dry warm spent (observe init dry warm spent terminal long) long

end
end Gacs.Paper.Frontier.Cradle.Glass.Quiet23
