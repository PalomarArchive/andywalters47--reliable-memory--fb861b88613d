module

public import Ports.Mask

/-! CLAUDE_1, 24 December 2026. §§18.3, 19.5-19.6, 20.2. **The strike need not fall on the row that is watched.** The
proofs of `Wait.WindowPast`, `Wait.WindowPrior` and `Wait.WindowBorn` ask only that the one strike of the period comes
after the capture and lies close enough to the reach of the row to exclude every other one there. A receiver's strike
does this for both its neighbours. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any
noncomputable section
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 4400
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 6000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
open Legal Live.Parity
open Seventeen.Locus Gap15 Cradle.Splice
open Stage.Doom
open Cradle.Glass
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Ridge Ridge.Barrier
open Cradle Ribbon Start.LiftSlot RS
open WorkBand.Cycle.Shelter.Curtain (Covers)
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {a b c d p q s t v w z : Time} {x y o : ℤ} {i : ℕ} {scar : Fin 2 → ℕ}

/-- The only damage near the row, some time after its capture. -/
structure Lone (e : j.RecoveryWindow) (y : ℤ) (t : Time) : Prop where
  after : e.u < t
  soon : 4*t ≤ 4*e.u+9*j.s.next.high
  near : ∀ x s, |y-x| < Ten.grip (j.s.next.B:ℤ) → t < s+5*j.s.next.high → s < t+5*j.s.next.high →
    j.h x s ∈ j.L.L.bad → |y-x| < 12*(j.s.B:ℤ) ∧ Twenty.narrow j.s t s
  reach : ∀ x, Stage.reach j e.y x → |y-x| < Ten.grip (j.s.next.B:ℤ)

/-- The capture itself was clean and the strike came later, so the central band has no earlier hit. -/
theorem Lone.past (h : Lone e y t) (cap : captures j.r j.h e.y e.u)
    (point : x ∈ Ten.I j.s.next.B e.y false) (before : s ≤ e.u)
    (left : t < s+5*j.s.next.high) : j.h x s ∉ j.L.L.bad := by
  intro bad
  have d : |y-x| < Ten.grip (j.s.next.B:ℤ) := by
    have b := Ten.in_I.mp point
    simp only [Bool.false_eq_true,ite_false] at b
    exact h.reach x (by unfold Stage.reach;omega)
  have close := (abs_lt.mp (h.near x s d left
    ((before.trans_lt h.after).trans_le le_self_add) bad).2).2
  apply cap.1.2.1 x point s (before.trans le_self_add) _ bad
  have fee (h : Time) : 15*h ≤ Fifteen.splitT Fifteen.paidIsland h := by
    have p : Fifteen.splitN Fifteen.paidIsland = 19668 := by decide
    have b : Twelve.p₂ = 2838 := rfl
    rw [Fifteen.splitT,tau,p,b,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  refine lt_of_lt_of_le (h.after.trans ?_) (add_le_add_right (fee j.s.high) s)
  rw [← NNReal.coe_lt_coe]
  push_cast
  linarith only [close]

theorem Lone.backArc (h : Lone e y t) (cap : captures j.r j.h e.y e.u) : BackArc e := by
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  have cost : attribSpan j.s ≤ j.s.next.high :=
    le_add_self.trans (history_paid (Gap15.affordable room))
  have extra : reachSpan j.s+6*j.s.high ≤ j.s.next.high := (inside_full j.s).trans cost
  have soon := h.soon
  have direct {i : ℕ} (on : i < j.s.Q) {z : ℤ}
      (h : 100*|z-Nineteen.place j.s e.y i| ≤ 9*(j.s.next.B:ℤ)) :
      z ∈ Ten.I j.s.next.B e.y false :=
    protected_pitch on (by rw [sub_self,abs_zero];exact_mod_cast (limits j.s).2.1) h
  constructor
  · obtain ⟨i,on,safe⟩ := farEnd j.s e.y y
    refine ⟨i,on,?_⟩
    intro z near w date time bad
    have b := Ten.in_I.mp (direct on near)
    simp only [Bool.false_eq_true,ite_false] at b
    refine safe z near (h.near z w (h.reach z (by unfold Stage.reach;omega)) ?_ ?_ bad).1
    · rify at soon time cost extra ⊢
      have p : (0:ℝ) ≤ reachSpan j.s := NNReal.coe_nonneg _
      have q : (0:ℝ) ≤ j.s.high := NNReal.coe_nonneg _
      linarith only [soon,time,cost,extra,p,q]
    have later := h.after
    rify at date later cost extra ⊢
    have p : (0:ℝ) ≤ reachSpan j.s := NNReal.coe_nonneg _
    have q : (0:ℝ) ≤ j.s.high := NNReal.coe_nonneg _
    linarith only [date,later,extra,p,q]
  intro v stop reach i on z near w date time
  apply h.past cap (direct on near) (date.trans stop)
  rify at soon reach time cost extra ⊢
  have p : (0:ℝ) ≤ reachSpan j.s := NNReal.coe_nonneg _
  have q : (0:ℝ) ≤ j.s.high := NNReal.coe_nonneg _
  linarith only [soon,reach,time,cost,extra,p,q]

/-- The strike soon after the first capture leaves the previous decoder's whole reach dry. -/
theorem Linked.dryLone (link : Linked e w z) (h : Lone e y t) (init : j.startBirth) :
    j.clearBand e.y (leadIn j.s w) (e.u-18*j.s.high) := by
  have born := Duet.Any.lag init link.cap (h.backArc link.cap)
  have big : 18*j.s.high ≤ e.u :=
    (mul_le_mul_of_nonneg_right
      (show (18:Time) ≤ 1200*j.s.Q by exact_mod_cast
        (show 18 ≤ 1200*j.s.Q by have := (stages j.s).1;omega)) zero_le).trans born.le
  have up := h.soon
  have later := h.after
  intro x near q reach stop bad
  have endAt : q+15*j.s.high ≤ e.u := by
    have budget := tsub_add_cancel_of_le big
    rify at budget stop ⊢;linarith only [budget,stop]
  have room := Nineteen.anchor_room j.s (room_of_width _ (Assembly.receiver.room g))
  have nearTime : t < q + 5*j.s.next.high := by
    have lead : w ≤ leadIn j.s w + 3*j.s.high := le_tsub_add
    have one : 1 ≤ j.s.high := by
      unfold Level.high
      exact_mod_cast (show 1 ≤ Eleven.upper j.s.plan.R j.s.n from (scales_pos j.s.plan.large j.s.n).2.2)
    have small := link.lag
    have brief : 1000*Nineteen.lookback j.s ≤ j.s.next.high := by
      have pay := Stage.passage_room j.s (Assembly.receiver.room g)
      rw [Nineteen.two_halves]
      rify at pay ⊢; linarith only [pay,NNReal.coe_nonneg (halfRead j.s)]
    have tiny : 1000*j.s.high ≤ j.s.next.high := by
      rify at room ⊢; linarith only [room,NNReal.coe_nonneg j.s.high,NNReal.coe_nonneg (Nineteen.lookback j.s:Time)]
    rify at lead reach small up one room brief tiny ⊢
    linarith only [lead,reach,small,up,one,room,brief,tiny]
  have order : q < t+5*j.s.next.high :=
    ((le_self_add.trans endAt).trans_lt later).trans_le le_self_add
  have close := (abs_lt.mp (h.near x q (h.reach x near) nearTime order bad).2).2
  rify at endAt later
  linarith only [endAt,later,close]

theorem Lone.findCut (h : Lone e y t) (init : j.startBirth) (s : Six.Schedule e)
    (cap : captures j.r j.h e.y e.u) (previous : Prior e) :
    ∃ w z b, Cut e w z b := by
  obtain ⟨w,z,prior⟩ := linkedPrior cap (s.above.date.1.trans s.above.date.2) previous
  have clean := prior.dryLone h init
  suffices cost : 3*j.s.high ≤ w by
    obtain ⟨p,b,eq,_,fin,go⟩ := prior.swept s cost clean
    exact ⟨w,z,b,prior,cost,clean,fin,p,eq,go⟩
  have born := Duet.Any.lag init cap (h.backArc cap)
  have size := (stages j.s).1
  have room := room_of_width j.s (Assembly.receiver.room g)
  have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have cover : 24*j.s.high ≤ e.u :=
    (mul_le_mul_of_nonneg_right
      (show (24:Time) ≤ 1200*j.s.Q by exact_mod_cast (show 24 ≤ 1200*j.s.Q by omega))
      zero_le).trans born.le
  by_contra! small
  rw [leadIn,tsub_eq_zero_of_le small.le] at clean
  have on : 0 < j.s.Q := by omega
  apply j.early_stamp init room prior.prev.1.2.2 on _
    (small.le.trans (mul_le_mul_of_nonneg_right (by norm_num) zero_le))
  intro x near v low _ bad
  have place := Ten.in_I.mp (Nineteen.test_interior on near)
  simp only [Bool.false_eq_true,ite_false] at place
  have early : v ≤ e.u-18*j.s.high := by
    apply le_tsub_of_add_le_right
    rify at cover low small ⊢
    linarith only [cover,low,small]
  exact clean x (by unfold Stage.reach;omega) v (by positivity) (early.trans le_self_add) bad

theorem Lone.big (h : Lone e y t) (init : j.startBirth) (cap : captures j.r j.h e.y e.u) :
    1300*j.s.high ≤ e.u :=
  (mul_le_mul_of_nonneg_right (by exact_mod_cast (show 1300 ≤ 1200*j.s.Q by
    have := (stages j.s).1;omega)) zero_le).trans (lag init cap (h.backArc cap)).le

/-- The reach of the colony is clean from two upper periods before the reading. -/
theorem Lone.band (h : Lone e y t) (init : j.startBirth) (cap : captures j.r j.h e.y e.u)
    (lead : e.u ≤ d+2*j.s.next.high) : j.clearBand e.y d (e.u-18*j.s.high) := by
  have large : 18*j.s.high ≤ e.u :=
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans (h.big init cap)
  have up := h.soon
  have later := h.after
  intro x near q reach stop bad
  have endAt : q+15*j.s.high ≤ e.u := by
    have budget := tsub_add_cancel_of_le large
    rify at budget stop ⊢;linarith only [budget,stop]
  have cost : 6*j.s.high ≤ j.s.next.high :=
    (mul_le_mul_of_nonneg_right (by norm_num : (6:Time) ≤ 56000001) zero_le).trans
      (le_add_self.trans (loss_room j))
  have nearTime : t < q + 5*j.s.next.high := by
    have pos := Damage.positive j.s
    rify at lead reach up cost pos ⊢
    linarith only [lead,reach,up,cost,pos]
  have order : q < t+5*j.s.next.high :=
    ((le_self_add.trans endAt).trans_lt later).trans_le le_self_add
  have close := (abs_lt.mp (h.near x q (h.reach x near) nearTime order bad).2).2
  rify at endAt later
  linarith only [endAt,later,close]

/-- The clean stretch is an entry, whether it starts inside the run or at time zero. -/
theorem Lone.entry (h : Lone e y t) (init : j.startBirth) (cap : captures j.r j.h e.y e.u)
    (row : cohort j.r j.h e.y (e.u-18*j.s.high)) :
    ∃ d p, e.u ≤ d+2*j.s.next.high ∧ p ≤ e.u-18*j.s.high ∧ Cradle.Glass.Entry j e.y d p (e.u-18*j.s.high) ∧
      (Spent (g:=g) j e.y (p+2400*(j.s.Q:Time)*j.s.high) (e.u-18*j.s.high) →
        p+2400*(j.s.Q:Time)*j.s.high+j.s.high+j.s.next.high ≤
          (e.u-18*j.s.high)+1000000000000000000000000000000*halfRead j.s) := by
  have floor := h.big init cap
  have pos := Damage.positive j.s
  have back : e.u-18*j.s.high+18*j.s.high = e.u := tsub_add_cancel_of_le
    ((mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans floor)
  rcases le_total (2*j.s.next.high) e.u with late|early
  · let d := e.u-2*j.s.next.high
    have date : d+2*j.s.next.high = e.u := tsub_add_cancel_of_le late
    have dry := h.band init cap date.ge
    have a := Blank.bandCharge j d
    have b := Blank.duration j
    have k := Blank.reserveCost j
    have l := Blank.room j
    have fit : d+101*Blank.cycleCost j ≤ e.u-18*j.s.high := by
      rify at back date b k l pos ⊢
      linarith only [back,date,b,k,l,pos]
    obtain ⟨p,small,broken⟩ := break_in_band dry (a.trans fit)
    refine ⟨d,p,date.ge,small.trans (a.trans fit),broken.entry,fun _ => ?_⟩
    have half : 2400*(j.s.Q:Time)*j.s.high = 2400*halfRead j.s := mul_assoc _ _ _
    rw [half]
    have m := small.trans a
    rify at back date b k l pos m ⊢
    linarith only [back,date,b,k,l,pos,m]
  have dry := h.band (d:=0) init cap (by rw [zero_add];exact early)
  have room : 1200*j.s.high ≤ e.u-18*j.s.high := by
    rify at back floor pos ⊢;linarith only [back,floor,pos]
  exact ⟨0,_,by rw [zero_add];exact early,room,startEntry init dry room,
    fun spent => (startStocked init dry row spent).elim⟩


/-- One strike in the reach of a wide guard excludes every other one within the grip. -/
theorem lone_near {x : ℤ} {a : Time} (wide : Twenty.guarded j.r j.h o a true)
    (hit : hitAt j.s j.L j.h o a true y t) (d : |y-x| < Ten.grip (j.s.next.B:ℤ))
    (left : t < s+5*j.s.next.high) (right : s < t+5*j.s.next.high)
    (bad : j.h x s ∈ j.L.L.bad) : |y-x| < 12*(j.s.B:ℤ) ∧ Twenty.narrow j.s t s := by
  let U := Eleven.size j.s.plan.large (j.s.n+1)
  let V := Eleven.size j.s.plan.large j.s.n
  let D := Ten.damage j.L.L.bad j.h
  have m : ¬marked j.s j.L j.h y t := fun k =>
    wide t hit.2.1 ⟨y,hit.1,(marked_iff j.r j.h y t).mpr k⟩
  have miss : ¬∀ W, Ten.Island V U D W → Ten.point y t ∉ W :=
    fun k => m (Ten.lift_boot ⟨(Ten.damage_iff ..).mpr hit.2.2,k⟩)
  push Not at miss
  obtain ⟨W,island,member⟩ := miss
  have touched : Ten.link U (Ten.point y t) (Ten.point x s) := by
    change Restore.near (Ten.grip (j.s.next.B:ℤ)) y x ∧
      Ten.within (5*(j.s.next.high:ℝ)) (-(t:ℝ)) (-(s:ℝ))
    refine ⟨by rw [abs_lt] at d; unfold Restore.near;omega,?_⟩
    rify at left right
    constructor <;> linarith only [left,right]
  have same := (Ten.far_iff _ _ _).mp island.2.2 _ member _ ((Ten.damage_iff ..).mpr bad) touched
  have place := Ten.island_span island member same
  have date := (Ten.close_bounds (Ten.island_close island member same)).2
  constructor
  · change Restore.near (12*(j.s.B:ℤ)) y x at place
    unfold Restore.near at place
    rw [abs_lt];omega
  change Ten.within (15*(j.s.high:ℝ)) (-(t:ℝ)) (-(s:ℝ)) at date
  unfold Twenty.narrow
  obtain ⟨a,b⟩ := date
  rw [abs_lt]
  constructor <;> linarith only [a,b]

/-- A strike on a colony, seen from a row at most two bodies away. -/
theorem lone_beside (wide : Twenty.guarded j.r j.h o a true) (hit : hitAt j.s j.L j.h o a false y t)
    (close : |e.y-o| ≤ 2*(j.s.next.B:ℤ)) (after : e.u < t) (soon : 4*t ≤ 4*e.u+9*j.s.next.high) :
    Lone e y t := by
  have pos : (0:ℤ) < j.s.next.B := by exact_mod_cast (limits j.s.next).2.1
  have place := Ten.in_I.mp hit.1
  simp only [Bool.false_eq_true,ite_false] at place
  rw [abs_le] at close
  refine ⟨after,soon,fun x s d l r b => lone_near wide ⟨Ten.in_I.mpr ?_,hit.2⟩ d l r b,?_⟩
  · simp only [ite_true]
    omega
  intro x near
  unfold Stage.reach at near
  unfold Ten.grip
  rw [abs_lt]
  omega

/-- A mask for the whole window protects the columns it leaves, up to the summit. -/
theorem shield_of (cov : Curtain.Covers e scar) (s : Six.Schedule e) (cap : captures j.r j.h e.y e.u) :
    Shield e s scar ∧
    ∀ f : Scalar.Symbols j.s, Twenty.outside scar f.val →
      ∀ k : Scalar.Bits j.s (Ribbon.receiver305 g).degree,
        let i := Caller.offset j.s f k
        Stage.inside j.s i (Twelve.reach+108) ∧
          ∀ n, Stage.around i (Twelve.reach+108) n →
            Fourteen.guard j.M j.h (Nineteen.place j.s e.y n) e.u true := by
  let A := Ribbon.receiver305 g
  obtain ⟨edge,covers⟩ := cov
  refine ⟨⟨edge,?_⟩,?_⟩
  · intro p away within bit fit
    obtain ⟨mid,safe⟩ := covers p away within bit fit
    have band := fun v d =>
      Curtain.priorStand s.above (room_of_width j.s (Assembly.receiver.room g)) mid safe cap
        (v:=v) d
    obtain ⟨life,free⟩ := Stage.patch_ready (mid.smaller (by decide))
      (safe.sub (by decide) le_rfl s.above.date.2) s.above.date.1 (fun v d => (band v d).1)
    exact ⟨life,fun v d => (band v ⟨d.1,d.2.le⟩).2 d.2,free⟩
  intro f away k
  have width := Height.width j.s A.scale
  have kt : k.val < 54*j.s.P := k.isLt.trans_eq width
  obtain ⟨mid,dry⟩ := covers _ away f.isLt _ kt
  exact ⟨mid.smaller (by decide), fun n h =>
    dry n (h.weaken (by decide)) _ ⟨le_rfl,s.above.date.1.trans s.above.date.2⟩⟩

theorem transfer_with (cov : Curtain.Covers e scar) (h : Cut e w z b) (cap : captures j.r j.h e.y e.u)
    (hold : j.undoomed e.y b) (s : Six.Schedule e) : Shield e s scar ∧ Carried e b scar := by
  obtain ⟨shield,quiet⟩ := shield_of cov s cap
  obtain ⟨clip,span⟩ := h.clipped hold
  have fee : byTime j.s (e.u-18*j.s.high) e.u 108 := by
    apply h.ceiling.ge.trans
    apply add_le_add le_rfl
    rw [Nat.cast_ofNat]
    have d := (limits j.s).2.2.2.2
    rify at d ⊢;linarith
  refine ⟨shield,?_⟩
  intro f away k
  let A := Ribbon.receiver305 g
  have on : Caller.offset j.s f k < j.s.Q := Scalar.inside (s:=j.s) A.scale f k
  obtain ⟨mid,guard⟩ := quiet f away k
  refine ⟨Caller.protectedEnd A j clip on span tsub_le_self fee mid ?_,
    Caller.spent A j clip on⟩
  intro n near v time
  exact shieldBack e h.link.cap h.dry (Nat.lt_of_succ_lt (Stage.around.inner mid near).2)
    (guard _ near) time.1 time.2

/-- The captured word of a row which finished a period before is that period's output. -/
theorem Cut.existing (c : Cut e w z b) (_init : j.startBirth) (cov : Curtain.Covers e scar) (s : Six.Schedule e)
    (cap : captures j.r j.h e.y e.u) :
    ∃ x b, Ten.clean j.U.L x ∧ (j.U.Tr x).1.kind ≠ .vac ∧ Shield e s scar ∧ Spells g j scar (b,j.U.Tr x) (oldAt e) := by
  have hold := stays e c cap
  obtain ⟨shield,trace⟩ := transfer_with cov c cap hold s
  let A := Ribbon.receiver305 g
  let x := atMachine A j e.y (seedAt j.s w) b
  have ridge := c.stretch
  have data : Two j e.y (seedAt j.s w) b x := actualFeeds A j ridge
  have on : 0 < j.s.Q := by have := (stages j.s).1; omega
  have kept : (issued A j x).kind ≠ .vac := by
    intro dead
    have die := (WorkBand.retire A j ridge data on).trans (decide_eq_true (Or.inr dead))
    exact Bool.false_ne_true ((hold 0 on).symm.trans die)
  have empty : x.center.2.1.kind ≠ .vac := fun no =>
    Bool.false_ne_true ((hold 0 on).symm.trans
      ((WorkBand.retire A j ridge data on).trans (decide_eq_true (Or.inl no))))
  have clean : j.proper x := WorkBand.Cycle.machineClean A j
  have live : (j.U.Tr x).1.kind ≠ .vac := fun bad =>
    kept (by rw [WorkBand.Finish.issuedExact A j clean];exact bad)
  refine ⟨x,WorkBand.Finish.toss A j e.y (seedAt j.s w) b,clean.1,live,shield,Spells.ofRails fun f away k => ?_⟩
  obtain ⟨alive,age⟩ := trace f away k
  have after := Caller.deliverHold A j alive age (Caller.young A j cap (Scalar.inside (s:=j.s) A.scale f k))
    (Scalar.rail j.s f)
  refine (after.trans (WorkBand.Banks.holdWord A j ridge data clean empty live f k)).trans ?_
  exact congrFun (congrFun (congrArg (RS.binaryCode (n:=checks j.s) (t:=4) (degree j.s A.degree)
    (header_room j.s A.scale)).encode (Ribbon.labels A.scale _)) f) k

theorem Lone.existing (h : Lone e y t) (init : j.startBirth) (cov : Curtain.Covers e scar) (s : Six.Schedule e)
    (cap : captures j.r j.h e.y e.u) (previous : Prior e) :
    ∃ x b, Ten.clean j.U.L x ∧ (j.U.Tr x).1.kind ≠ .vac ∧ Shield e s scar ∧ Spells g j scar (b,j.U.Tr x) (oldAt e) := by
  obtain ⟨w,z,b,c⟩ := h.findCut init s cap previous
  exact c.existing init cov s cap

/-- The captured word of a new row is its print. -/
theorem Lone.print (h : Lone e y t) (init : j.startBirth) (cov : Curtain.Covers e scar) (s : Six.Schedule e)
    (cap : captures j.r j.h e.y e.u) (fresh : ¬Prior e) :
    ∃ dye, Shield e s scar ∧ Spells g j scar (asleep j.s dye) (oldAt e) := by
  have pos := Damage.positive j.s
  have floor := h.big init cap
  have back : e.u-18*j.s.high+18*j.s.high = e.u := tsub_add_cancel_of_le
    ((mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans floor)
  have low : Nineteen.settled j.r j.h e.y (e.u-18*j.s.high) := by
    intro q hq near
    apply calm cap _ (hq.trans tsub_le_self)
    rify at back near pos ⊢;linarith only [back,near,pos]
  obtain ⟨d,p,lead,due,entry,room⟩ := h.entry init cap low.now.1.cohort
  rcases entry.split init low room with recent|⟨c,pc,ct,stamp,rows⟩
  · obtain ⟨dye,ink⟩ := recent.letters low.now.1.cohort
    obtain ⟨shield,quiet⟩ := shield_of cov s cap
    refine ⟨dye,shield,Spells.ofRails ?_⟩
    intro f away k
    have on : Caller.offset j.s f k < j.s.Q := Scalar.inside (s:=j.s) (Ribbon.receiver305 g).scale f k
    obtain ⟨_,guard⟩ := quiet f away k
    refine (keep cap entry.dry ?_ on (guard _ (by unfold Stage.around;omega)) _).trans
      (ink f (fun l => shield.1 ▸ away 0) k)
    exact entry.before.trans due
  refine (fresh (priorOf cap entry.dry ?_ lead ct stamp rows)).elim
  refine (add_le_add (le_self_add.trans entry.before) ?_).trans pc
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 56000010 ≤ 1200*j.s.Q by
    have := stockWidth j;omega)) zero_le

/-- **A strike near a row after its capture finds a codeword there, under any mask that covers the window**, and its
letter keeps the colony. -/
theorem Lone.spelled_live (h : Lone e y t) (init : j.startBirth) (cov : Curtain.Covers e scar) (s : Six.Schedule e)
    (cap : captures j.r j.h e.y e.u) :
    ∃ z : j.U.S, z.2.1.kind ≠ .vac ∧ Shield e s scar ∧ Spells g j scar z (oldAt e) := by
  by_cases previous : Prior e
  · obtain ⟨x,b,_,live,shield,word⟩ := h.existing init cov s cap previous
    exact ⟨_,live,shield,word⟩
  obtain ⟨d,shield,word⟩ := h.print init cov s cap previous
  exact ⟨_,(idle j.s.next d).property,shield,word⟩

theorem Lone.spelled (h : Lone e y t) (init : j.startBirth) (cov : Curtain.Covers e scar) (s : Six.Schedule e)
    (cap : captures j.r j.h e.y e.u) :
    ∃ z : j.U.S, Solid z ∧ Shield e s scar ∧ Spells g j scar z (oldAt e) := by
  obtain ⟨z,live,rest⟩ := h.spelled_live init cov s cap
  exact ⟨z,fun gone => (live gone).elim,rest⟩

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any.Lone.spelled
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any.lone_beside
