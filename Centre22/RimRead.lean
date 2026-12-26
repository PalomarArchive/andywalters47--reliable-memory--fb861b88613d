module

public import Gacs.Paper.Frontier.WorkBandActive
public import Centre22.Pin
public import Provenance22.Backwatch

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Hinge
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

open WorkBand

theorem gate (last : LastStamp j e.x c e.v) (prior : l+2*j.s.high = c)
    (strip : j.RimStrip e.x l h (j.s.Q/2))
    (early : j.openAge e.x (j.s.Q/2) (l+j.s.high))
    (high : ¬j.belowAt e.x (j.s.Q/2) h) (after : c < h)
    (clear : j.clearBand e.x (l+100*j.s.high) e.v)
    (live : j.undoomed e.x h) : e.v ≤ splitEnd j.s h := by
  have pos := Damage.positive j.s
  have date : l+j.s.high ≤ h := by rify at prior after pos ⊢; linarith only [prior,after,pos]
  let m := j.s.Q/2
  have on := Nat.lt_of_succ_lt strip.inside.2
  let y := Nineteen.place j.s e.x m
  have run : MemberRun j.A y (l+j.s.high) h :=
    ⟨j.ground,date,fun v f => ((strip.rows v ⟨le_self_add.trans f.1,f.2⟩).2.2 _ on).2,
      fun v f => strip.safe _ on _ ⟨le_self_add.trans f.1,f.2⟩⟩
  let d := l+100*j.s.high
  have margin : d+(Stage.lead j.s:Time)*j.s.high ≤ h := by
    by_contra! short
    have span : h ≤ (l+j.s.high)+((Stage.lead j.s+100:ℕ):Time)*j.s.high := by
      apply le_trans short.le
      unfold d
      push_cast
      rify at pos ⊢;linarith
    have drift := j.body_drift run span (fun _ u => (strip.before_cut on u.1 u.2).2)
    change (stateRow j.r j.h e.x h (j.s.Q/2)).age.val ≤
      (stateRow j.r j.h e.x (l+j.s.high) (j.s.Q/2)).age.val + 2*(Stage.lead j.s+100)+2 at drift
    have q := (stages j.s).1
    unfold Stage.lead at drift
    unfold Stage.belowAt at high
    unfold Stage.openAge at early
    omega
  by_contra! slow
  have ld : l ≤ d := le_self_add
  have fin := FinishSpan.end_later j.s h
  have dry : j.clearBand e.x d (splitEnd j.s h) :=
    fun x atX t lo hi => clear x atX t lo (hi.trans (add_le_add_left slow.le _))
  have entry : j.BodyStrip e.x d h (j.s.Q/2) :=
    ⟨strip.fund,strip.inside,fun x atX t lo hi => dry x atX t lo (hi.trans
      (add_le_add_left fin _)),fun k good t a => strip.safe k good t ⟨ld.trans a.1,a.2⟩,
      fun t a _ => strip.rows t ⟨ld.trans a.1,a.2⟩,fun t a => strip.low t ⟨ld.trans a.1,a.2⟩⟩
  obtain ⟨v,t,near,next,bound,_,old,cap⟩ :=
    entry.physical_capture (Assembly.receiver.room g) margin dry high live
  apply last.final _ _ (bound.trans_lt slow) cap
  apply after.trans
  by_contra! earlier
  have close : t ≤ v+2*j.s.high := by
    rw [two_mul,←add_assoc]
    exact earlier.trans (near.le.trans le_self_add)
  exact (cap.2.1 v next.le close).2.not_high old


/-- On the actual home, obtain all the guards from one side strike.
The only extra condition is that this point is outside the tested body. -/
theorem sides (init : j.startBirth) (last : LastStamp j e.x c e.v)
    (prior : Blackout j e) (native : ¬DryVacant j e) (no : ¬Passage j e)
    (on : j.reach e.x y) (near : c < q+23*j.s.high) (endAt : q ≤ c+3*j.s.high)
    (bad : j.h y q ∈ j.L.L.bad) (outside : y ∉ Ten.I j.s.next.B e.x false) :
    ∃ l, l+2*j.s.high = c ∧ j.rimClear e.x l e.v ∧ j.pitchGuard e.x l e.v ∧
      j.clearBand e.x (l+100*j.s.high) e.v := by
  have pos := Damage.positive j.s
  have row := e.cap.1.2.2
  obtain ⟨x,b,owner⟩ := FirstInk.latest (Sprout.stamped row (show 0 < j.s.Q by
    have := stockWidth j;omega))
  have bc := Provenance.ordered prior last owner
  have existsHit : ∃ X z, Damage.Hit j e.x c e.v X z := by
    by_contra absent
    exact native ⟨c,last,fun X z hit => absent ⟨X,z,hit⟩⟩
  obtain ⟨X,z,hit⟩ := existsHit
  have bz : b ≤ z+2000000*j.s.high :=
    (bc.trans hit.2.1.le).trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have time := Blackout.hitTiming init no last.recent owner bz hit
  have late : e.v+halfRead j.s < z+j.s.next.high :=
    (add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num)) _).trans_lt time
  obtain ⟨young,cluster⟩ := Backwatch.prior_watch last hit late
  let d := c-j.s.next.high+200*j.s.high
  have fee : 56000001*j.s.high ≤ j.s.next.high := le_add_self.trans (loss_room j)
  have room : d+23*j.s.high < c := by
    have bound := Provenance.prior_room j young
    change d+j.s.next.high ≤ c+203*j.s.high at bound
    rify at bound fee pos ⊢;linarith only [bound,fee,pos]
  have start : 2*j.s.high ≤ c := by
    rify at young fee pos ⊢;linarith only [young,fee,pos]
  obtain ⟨l,eq⟩ := exists_add_of_le start
  rw [add_comm] at eq
  have anchor : Damage.Hit j e.x d e.v y q := by
    refine ⟨on,?_,endAt.trans (add_le_add_left last.strict.le _),bad⟩
    rify at room near pos ⊢;linarith only [room,near,pos]
  have close := cluster.close anchor
  have price : (500:ℤ)*j.s.B ≤ (j.s.next.B:ℤ) := by
    rw [(limits j.s).1]
    exact_mod_cast Nat.mul_le_mul_right j.s.B (show 500 ≤ j.s.Q by have := Debit.broadWidth j;omega)
  have safe (p : ℤ) (edge : j.rim e.x p) (u : Time) (lo : l ≤ u) (hi : u ≤ e.v) :
      Fourteen.guard j.M j.h p u true := by
    obtain ⟨i,valid,dist⟩ := edge
    apply Fourteen.cover
    rintro t tail early ⟨a,there,wound⟩
    change u < t+4*j.s.high at tail
    change t ≤ u+3*j.s.high at early
    have range : 100*|a-pitch j e.x i| ≤ 9*(j.s.next.B:ℤ) := by
      rw [Ten.in_I] at there
      simp only [ite_true,show j.M.B = j.s.B from rfl] at there
      change 100*|a-Nineteen.place j.s e.x i| ≤ _
      rw [abs_le] at dist
      rw [abs_eq_max_neg]
      omega
    have other : Damage.Hit j e.x d e.v a t := by
      refine ⟨Damage.in_reach j valid range,?_,early.trans (add_le_add_left hi _),wound⟩
      rify at eq lo tail room pos ⊢;linarith only [eq,lo,tail,room,pos]
    have left := close.1
    have right := (cluster.close other).1
    apply outside
    apply Nineteen.test_interior valid
    unfold Restore.near at left right
    rw [Ten.in_I] at there
    simp only [ite_true,show j.M.B = j.s.B from rfl] at there
    rw [abs_le] at dist
    rw [abs_eq_max_neg]
    omega
  refine ⟨l,eq.symm,fun p site t depth hi => safe p site t (le_self_add.trans depth.le) hi,
    fun i valid t date => safe _ (j.rim_self valid) t date.1 date.2,?_⟩
  have cap : z+40*j.s.high ≤ l+100*j.s.high := by
    have nearZ := close.2.2
    rify at eq pos endAt nearZ ⊢;linarith only [eq,pos,endAt,nearZ]
  exact fun p site u lo hi => cluster.dry p site u (cap.trans_lt lo) hi

open Live.Desk

theorem no_scrub (last : LastStamp j e.x c e.v)
    (current : captures j.r j.h e.x e.v) (link : linkedDates j.r j.h e.x c e.v)
    (vacant : RawPrint j e.x c = j.U.L.vacancy.vac)
    (date : l+2*j.s.high = c) (rim : j.rimClear e.x l e.v)
    (safe : j.pitchGuard e.x l e.v) (_clear : j.clearBand e.x (l+100*j.s.high) e.v) :
    False := by
  let A := Ribbon.receiver305 g
  have room : Lift21.wideEnough ≤ j.s.plan.R := Assembly.receiver.room g
  have fund : Gap15.funded j.s := Gap15.affordable (le_trans (by decide) room)
  have first := last.stamp
  obtain ⟨z,uz,zw,_,_,_,high⟩ := another_capture j.gridline first current last.strict link
  let lo := l
  let u := c
  let o := e.x
  have prior : lo ≤ u := le_self_add.trans date.le
  have small (t : Time) (l : lo ≤ t) (r : t ≤ u) :=
    first.2.1 t r (date.ge.trans (add_le_add_left l _))
  have space := split_room j.s room
  have q := (stages j.s).1
  have early (t : Time) (l : lo ≤ t) (r : t ≤ u) : j.openAge o (j.s.Q/2) t := by
    have bound := (small t l r).2
    change 4*(stateRow j.r j.h o t (j.s.Q/2)).age.val ≤ 3*j.s.Q at bound
    unfold openAge
    unfold newRange at space
    omega
  have late : ¬j.belowAt o (j.s.Q/2) z := by
    change 4*j.s.U ≤ 4*(stateRow j.r j.h o z (j.s.Q/2)).age.val + 3*j.s.Q at high
    unfold belowAt
    omega
  obtain ⟨hi,l,h,stop,before⟩ := j.find_high (early _ le_rfl prior)
    (b:=z) ⟨z,⟨prior.trans uz.le,le_rfl⟩,late⟩
  have next : u < hi := lt_of_not_ge fun r => stop (early hi l.le r).early
  have endAt := h.trans_lt zw
  have run : j.RimStrip o lo hi (j.s.Q/2) :=
    ⟨fund,⟨by omega,by omega⟩,
      fun x hx t d le => rim x hx t d (le.trans endAt.le),
      fun i h t d => safe i h t ⟨d.1,d.2.trans endAt.le⟩,
      fun t ht cold => (small t ht.1 (cold.le.trans date.le)).1,before⟩
  have one : lo+j.s.high ≤ u := by
    apply le_trans _ date.le
    rw [two_mul]
    exact add_le_add_right le_self_add _
  have time := one.trans next.le
  have paid := run.reached time (early _ le_self_add one) stop
  have size : 400000000 ≤ j.s.plan.R := le_trans (by decide) room

  have b : Stretch j o lo hi (j.s.Q/2) :=
    ⟨run,size,(small lo le_rfl prior).2.opening,time,stop⟩
  have continues : ¬Stage.Doom.agreed j o hi := by
    intro retirement
    apply Stage.Doom.settled_exit o run room _ paid rim stop retirement ⟨endAt.le,current.2.1⟩
    intro t ht
    obtain ⟨r,_,tr,near,stamp⟩ := link t ⟨next.le.trans ht.1,ht.2⟩
    exact ⟨r,tr,near,stamp⟩
  let x := atMachine A j o lo hi
  have data : WorkBand.Two j o lo hi x := actualFeeds A j b
  have empty : x.center.2.1.kind = .vac := (machineKind A j b ⟨prior,next.le⟩ last.stamp).trans
    (congrArg (fun z : j.U.S => z.2.1.kind) vacant)
  exact (WorkBand.kept_pair A j b data continues).1 empty

theorem rim_scrub (last : LastStamp j e.x c e.v)
    (current : captures j.r j.h e.x e.v) (link : linkedDates j.r j.h e.x c e.v)
    (vacant : RawPrint j e.x c = j.U.L.vacancy.vac)
    (date : l+2*j.s.high = c) (rim : j.rimClear e.x l e.v)
    (safe : j.pitchGuard e.x l e.v) (clear : j.clearBand e.x (l+100*j.s.high) e.v) :
    RawPrint j e.x e.v = (false,Control.Natal.print j.s.next false,fun _ => false) := by
  exact (no_scrub last current link vacant date rim safe clear).elim

theorem rim_read (init : j.startBirth) (last : LastStamp j e.x c e.v)
    (prior : Blackout j e) (native : ¬DryVacant j e) (no : ¬Passage j e)
    (link : linkedDates j.r j.h e.x c e.v) (vacant : RawPrint j e.x c = j.U.L.vacancy.vac)
    (on : j.reach e.x y) (near : c < q+23*j.s.high) (endAt : q ≤ c+3*j.s.high)
    (bad : j.h y q ∈ j.L.L.bad) (outside : y ∉ Ten.I j.s.next.B e.x false) :
    sealedRead (g:=g) j e := by
  obtain ⟨l,date,rim,safe,clear⟩ := sides init last prior native no on near endAt bad outside
  have current := e.cap
  exact (no_scrub last current link vacant date rim safe clear).elim

end
end Gacs.Paper.Frontier.Cradle.Glass.Hinge

