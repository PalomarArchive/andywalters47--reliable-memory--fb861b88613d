module

public import Passage22.Stamp
public import Spent21.Result
public import Renewal21.Continuity
public import Return21.Letters
public import Reset21.Source
public import Wait.WindowHome

/-! CLAUDE_1, 22 December 2026. §§19.5, 20.2-20.3. A clean stretch ending in a settled row either
still holds the print of its first owner or contains a strict capture linked to the endpoint.
`Entry.source`, `settledFrom` and `occupiedFrom` are the lab's `BrokenRow.source`,
`settledCandidate` and `occupied`, with the paid opening replaced by the two facts they use. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


open Spine.Passage.Chain
variable {d : Time}


/-- A clean stretch with an ordinary restart. It may begin at time zero. -/
structure Entry (j : MachineStage g) (o : ℤ) (d p t : Time) : Prop where
  dry : j.clearBand o d t
  before : d+10*j.s.high ≤ p
  window : ReturnWindow j o p t
  reserve : ∀ {v : Time}, p ≤ v → v ≤ t → Nineteen.reserve j.s j.L j.h o v

theorem BrokenRow.entry (row : BrokenRow j o d p t) : Entry j o d p t :=
  ⟨row.dry,((add_le_add le_self_add (mul_le_mul_of_nonneg_right
    (by norm_num : (10:Time) ≤ 56000010) zero_le)).trans row.paid),row.window,
    fun a b => row.reserve a b⟩

theorem Entry.source (window : Entry j o d p t)
    (row : cohort j.r j.h o t)
    (early : p+2400*(j.s.Q:Time)*j.s.high ≤ v) (done : v ≤ t)
    (base : Twelve.colony X (atCell j.A ⟨X,v⟩).toHead = o)
    (old : Mature (atCell j.A ⟨X,v⟩) (15000000*j.s.Q)) :
    ∃ x b, FreshSource j o p x b t := by
  have terminal := Sprout.stamped row (show 0 < j.s.Q by have := (stages j.s).1;omega)
  have pv : p ≤ v := le_self_add.trans early
  let M := (j.s.Q:Time)*j.s.high
  have high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have qsize := (stages j.s).1
  have wide : 3*j.s.high ≤ M :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 3 ≤ j.s.Q by omega)) zero_le
  rw [mul_assoc] at early
  change p+2400*M ≤ v at early
  obtain ⟨a,aa⟩ := exists_add_of_le (show 1190*M ≤ v by
    rify at early high wide ⊢;linarith only [early,high,wide,NNReal.coe_nonneg p])
  let w := a+2*j.s.high
  let u := w+600*M
  have floor : 2*j.s.high ≤ a := by
    rify at early high wide aa ⊢;linarith only [early,high,wide,aa,NNReal.coe_nonneg p]
  have span : v ≤ a+reachSpan j.s := by
    unfold reachSpan
    rw [mul_assoc]
    change v ≤ a+10000000*M
    rify at aa high wide ⊢;linarith only [aa,high,wide]
  have pw : p+1200*M ≤ w := by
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
  have scan : Survey j o a v := fun i site => ⟨window.window.clear _ done (pv.trans le_self_add) i site,floor,span⟩
  have sheet := oldSurvey j (Ridge.Sprout.funds j) scan base old le_rfl (sw.trans_le le_self_add) pay
  have gap (X : ℤ) (q : Time) (lo : w ≤ q) (hi : q ≤ w+600*(j.s.Q:Time)*j.s.high)
      (active : belonging j.A o X q) : False := by
    obtain ⟨i,on,rfl⟩ := Cradle.Splice.spot active
    rw [mul_assoc] at hi
    exact ((sheet i on).1 _ (sw.trans_le lo) hi).1.former active.2
  obtain ⟨Y,n,st,finish,act⟩ := firstFrom terminal endAt (.inr gap)
  obtain ⟨x,b,last⟩ := latest terminal
  refine ⟨x,b,window.window,?_,last⟩
  rw [mul_assoc]
  exact pw.trans (st.trans (last.2.2 Y n finish act))


theorem ReturnRow.settledFrom (seed : ReturnRow j o p b t a w dye) (start₀ : j.startBirth) (owner : LastOwner (g:=g) j o x b t)
    (row₀ : cohort j.r j.h o t) (stock : LastStock (g:=g) j o b t q n)
    (long : w+(j.s.compute:Time)*j.s.low ≤ t) (dry : Entry j o d p t) :
    ∃ k, b ≤ k ∧ k ≤ q+1+3000000000000*j.s.high ∧
      k < w+(j.s.compute:Time)*j.s.low ∧ candidate j.r j.h o k ∧ patient j.r j.h o k := by
  obtain ⟨v,start,limit,soon,band⟩ := seed.settling start₀ owner row₀ stock long
  have stop := soon.le.trans long
  have wb := le_self_add.trans seed.date.le
  have warm := seed.ready
  have floor := seed.floor
  have past := seed.start.trans (le_self_add.trans (warm.le.trans (wb.trans start)))
  have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have middle : j.s.Q/2 < j.s.Q := by have := (stages j.s).1;omega
  let endAt := v+900000000001*j.s.high
  obtain ⟨row,i,site,young⟩ := band
  have room : v ≤ endAt := le_self_add
  have base : w ≤ v := wb.trans start
  have lowStart := row v ⟨le_rfl,room⟩
  have near := pitch_distance (n:=j.s.Q/2) lowStart.2.1 site _ middle (by omega) (by omega)
  obtain ⟨y,early,late,cand,_⟩ := Stage.WindowCost.LiveWindow.stamp
    (j:=j) (dry.reserve (past.trans le_self_add) stop) (row _ ⟨room,le_rfl⟩)
  have margin : v+settleSpan j.s ≤ y := by
    apply le_of_add_le_add_right
    refine le_trans ?_ late.le
    rw [add_assoc]
    refine add_le_add le_rfl ((add_le_add (settle_cap j.s) le_rfl).trans ?_)
    rw [←add_one_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  refine ⟨y,start.trans (le_self_add.trans margin),early.trans limit,early.trans_lt soon,cand,?_⟩
  intro h hy bound
  have vh := le_of_add_le_add_right (margin.trans bound)
  have hEnd := hy.trans early
  refine ⟨row h ⟨vh,hEnd⟩,?_⟩
  let x := pitch j o (j.s.Q/2)
  have seen : Seventeen.MemberRun j.A x v h := by
    refine ⟨j.ground,vh,fun u range => ((row u ⟨range.1,range.2.trans hEnd⟩).2.2 _ middle).2,?_⟩
    intro u range
    have aw : a ≤ w := le_self_add.trans warm.le
    have area : Search j.s j.L j.h x u u :=
      ⟨seed.window.clear u ((range.2.trans hEnd).trans stop) ((past.trans range.1).trans le_self_add) _ middle,
        floor.trans (aw.trans (base.trans range.1)),le_self_add⟩
    exact (j.see area (by simp) le_rfl le_rfl u le_rfl (lt_add_of_pos_right _ pos)).2
  have drift := j.body_drift seen (n:=900000000001) (by simpa only [Nat.cast_ofNat] using hEnd) (by
    intro y when
    have late := when.2.trans hEnd
    have age := seed.young (base.trans when.1)
      (late.trans stop) (late.trans_lt soon) middle (Sprout.stamped (row y ⟨when.1,late⟩).cohort middle)
    change posAge j x y < j.s.U-1
    exact age.trans_le (by have := Cradle.Glass.half j.s;omega))
  change posAge j x h ≤ posAge j x v + 2*900000000001 + 2 at drift
  change posAge j x v ≤ posAge j (pitch j o i) v + j.s.Q/2 at near
  change 4*posAge j x h ≤ 3*j.s.Q
  omega


theorem ReturnRow.occupiedFrom (seed : ReturnRow j o p b t a w dye)
    (src : FreshSource j o p x b t) (init : j.startBirth)
    (row : cohort j.r j.h o t) (stock : LastStock (g:=g) j o b t q n)
    (long : w+(j.s.compute:Time)*j.s.low ≤ t) {d : Time} (dry : Entry j o d p t) :
    ∃ c, b ≤ c ∧ c < t ∧ captures j.r j.h o c ∧ j.U.L.present (fromRow j.r j.h o c) := by
  obtain ⟨k,bk,limit,soon,candidate,full⟩ := seed.settledFrom init src.owner row stock long dry
  have cost : attribSpan j.s ≤ j.s.next.high :=
    le_add_self.trans (history_paid (Sprout.funds j))
  have next : reachSpan j.s ≤ j.s.next.high :=
    le_self_add.trans ((inside_full j.s).trans cost)
  have budget : k ≤ b+j.s.next.high := by
    apply (limit.trans (stockEnd stock)).trans
    apply add_le_add_right
    refine le_trans ?_ next
    unfold reachSpan
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) zero_le
  obtain ⟨c,bc,ck,cap⟩ := relativeCapture src.owner bk budget candidate full
  have ct := ck.trans_lt (soon.trans_le long)
  have fresh : FreshReturn j o c := by
    refine ⟨p,x,b,src.truncate bc ct.le,?_⟩
    rw [←seed.date,add_right_comm w]
    exact add_lt_add_left (ck.trans_lt soon) _
  obtain ⟨color,ink⟩ := fresh.letters cap.1.2.2
  have word := (Nineteen.raw_at j.r j.h j.gridline cap).trans ink.word
  refine ⟨c,bc,ct,cap,?_⟩
  apply (congrArg j.U.L.present word).mpr
  exact fun bad => Kind.noConfusion (show Kind.latent = .vac from bad)


/-- After the restart the row still carries its first print, or some capture is linked to it. -/
theorem Entry.split (entry : Entry j o d p t) (init : j.startBirth)
    (low : Nineteen.settled j.r j.h o t)
    (empty : Spent (g:=g) j o (p+2400*(j.s.Q:Time)*j.s.high) t →
      p+2400*(j.s.Q:Time)*j.s.high+j.s.high+j.s.next.high ≤
        t+1000000000000000000000000000000*halfRead j.s) :
    FreshReturn j o t ∨ ∃ c, p+1200*(j.s.Q:Time)*j.s.high ≤ c ∧ c < t ∧ captures j.r j.h o c ∧
      ∀ q ∈ Set.Icc c t, cohort j.r j.h o q := by
  have row : cohort j.r j.h o t := low.now.1.cohort
  have size : 4000000000000 ≤ j.s.Q := by have := stockWidth j;omega
  have pos := Damage.positive j.s
  have cost : 56000010*j.s.high ≤ 1200*(j.s.Q:Time)*j.s.high :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 56000010 ≤ 1200*j.s.Q by omega)) zero_le
  have dp : d ≤ p := le_self_add.trans entry.before
  have join {c : Time} (first : p+1200*(j.s.Q:Time)*j.s.high ≤ c) (ct : c < t)
      (cap : captures j.r j.h o c) (ban : ∀ q ∈ Set.Ioc c t, ¬j.physicalConversion o q) :
      p+1200*(j.s.Q:Time)*j.s.high ≤ c ∧ c < t ∧ captures j.r j.h o c ∧
        ∀ q ∈ Set.Icc c t, cohort j.r j.h o q := by
    refine ⟨first,ct,cap,renewed_rows (a:=d) ⟨entry.dry,?_,ct,cap,ban,low⟩⟩
    unfold clockDate
    exact (add_le_add dp (by simpa only [Nat.cast_ofNat] using cost)).trans first
  by_cases stocked : Spent (g:=g) j o (p+2400*(j.s.Q:Time)*j.s.high) t
  · right
    let w := p+2400*(j.s.Q:Time)*j.s.high
    have strip : Thrust.Strip j o d (w+j.s.high) t :=
      ⟨init,entry.dry,entry.before.trans (le_self_add.trans le_self_add),
        fun v r => stocked v ⟨le_self_add.trans r.1,r.2⟩,row⟩
    obtain ⟨c,wc,ct,cap⟩ := strip.capture (empty stocked)
    refine ⟨c,join ?_ ct cap ?_⟩
    · refine le_trans ?_ (le_self_add.trans wc.le)
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) zero_le) zero_le) _
    intro q date conv
    have pc : p ≤ c := le_self_add.trans (le_self_add.trans wc.le)
    obtain ⟨i,on,r,rq,qr,read⟩ := entry.window.terminalRead ⟨pc.trans_lt date.1,date.2⟩ conv
    have late : w ≤ r := (lt_of_add_lt_add_right ((wc.trans date.1).trans qr)).le
    exact stocked r ⟨late,rq.le.trans date.2⟩ _ read.base
      ⟨read.stock.live,read.stock.former,
        read.stock.age.trans (Nat.add_le_add_left (Nat.zero_le _) _)⟩
  unfold Spent at stocked
  push Not at stocked
  obtain ⟨v,range,X,base,old⟩ := stocked
  obtain ⟨x,b,src⟩ := entry.source row range.1 range.2 base old
  obtain ⟨a,w,dye,seed,_⟩ := src.datedSource
  by_cases soon : t < w+(j.s.compute:Time)*j.s.low
  · left
    refine ⟨p,x,b,src,?_⟩
    rw [←seed.date,add_right_comm w]
    exact add_lt_add_left soon _
  right
  obtain ⟨q,n,stock⟩ := src.lastStock row seed.late
  obtain ⟨c,bc,ct,cap,_⟩ := seed.occupiedFrom src init row stock (not_lt.mp soon) entry
  have pb := le_self_add.trans src.paid
  exact ⟨c,join (src.paid.trans bc) ct cap
    fun _ date => src.toReturnWindow.noConversion stock pb bc cap.1.2.2 date⟩

end
end Gacs.Paper.Frontier.Cradle.Glass

#print axioms Gacs.Paper.Frontier.Cradle.Glass.Entry.split
