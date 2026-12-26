module

public import Wait.WindowStart
public import Blank22.Price

/-! CLAUDE_1, 22 December 2026. §§18.3, 19.5-19.6, 20.2-20.3. A strike soon after the first reading
of a colony with no earlier commitment. The stretch before the strike is clean, so the colony still
holds the print of its first owner eighteen dwells before the reading, and the settled row keeps it
until then. -/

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
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {c d p q t v w z : Time} {x y : ℤ} {i : ℕ} {dye : Bool} {scar : Fin 2 → ℕ}

theorem big (init : j.startBirth) (h : Struck e y t) (cap : captures j.r j.h e.y e.u) :
    1300*j.s.high ≤ e.u :=
  (mul_le_mul_of_nonneg_right (by exact_mod_cast (show 1300 ≤ 1200*j.s.Q by
    have := (stages j.s).1;omega)) zero_le).trans (lag init cap (h.backArc cap)).le

/-- The reach of the colony is clean from two upper periods before the reading. -/
theorem Struck.band (h : Struck e y t) (init : j.startBirth) (cap : captures j.r j.h e.y e.u)
    (lead : e.u ≤ d+2*j.s.next.high) : j.clearBand e.y d (e.u-18*j.s.high) := by
  have large : 18*j.s.high ≤ e.u :=
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans (big init h cap)
  have up := h.soon
  have later := h.after
  intro x near q reach stop bad
  have endAt : q+15*j.s.high ≤ e.u := by
    have budget := tsub_add_cancel_of_le large
    rify at budget stop ⊢;linarith only [budget,stop]
  have dist : |y-x| < Ten.grip (j.s.next.B:ℤ) := by
    have place := Ten.in_I.mp h.hit.1
    simp only [Bool.false_eq_true,ite_false] at place
    unfold Stage.reach at near
    unfold Ten.grip
    rw [abs_lt]
    omega
  have cost : 6*j.s.high ≤ j.s.next.high :=
    (mul_le_mul_of_nonneg_right (by norm_num : (6:Time) ≤ 56000001) zero_le).trans
      (le_add_self.trans (loss_room j))
  have nearTime : t < q + 5*j.s.next.high := by
    have pos := Damage.positive j.s
    rify at lead reach up cost pos ⊢
    linarith only [lead,reach,up,cost,pos]
  have order : q < t+5*j.s.next.high :=
    ((le_self_add.trans endAt).trans_lt later).trans_le le_self_add
  have close := (abs_lt.mp (h.near dist nearTime order bad).2).2
  rify at endAt later
  linarith only [endAt,later,close]

/-- The clean stretch is an entry, whether it starts inside the run or at time zero. -/
theorem Struck.entry (h : Struck e y t) (init : j.startBirth) (cap : captures j.r j.h e.y e.u)
    (row : cohort j.r j.h e.y (e.u-18*j.s.high)) :
    ∃ d p, e.u ≤ d+2*j.s.next.high ∧ p ≤ e.u-18*j.s.high ∧ Cradle.Glass.Entry j e.y d p (e.u-18*j.s.high) ∧
      (Spent (g:=g) j e.y (p+2400*(j.s.Q:Time)*j.s.high) (e.u-18*j.s.high) →
        p+2400*(j.s.Q:Time)*j.s.high+j.s.high+j.s.next.high ≤
          (e.u-18*j.s.high)+1000000000000000000000000000000*halfRead j.s) := by
  have floor := big init h cap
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

/-- Membership and low age hold throughout the last clearing time. -/
theorem calm (cap : captures j.r j.h e.y e.u) (lo : e.u ≤ q+200*j.s.high) (hi : q ≤ e.u) :
    members j.r j.h e.y q ∧ lowRow j.r j.h e.y q := by
  apply cap.patient q hi (lo.trans (add_le_add_right _ _))
  rw [settle_full j.s (by have := stockWidth j;omega)]
  exact mul_le_mul_of_nonneg_right (by norm_num) zero_le

/-- Clean outer band before the cut, and the capture's own clean zone after it. -/
theorem lateClean (cap : captures j.r j.h e.y e.u) (dry : j.clearBand e.y d (e.u-18*j.s.high))
    (point : x ∈ Ten.I j.s.next.B e.y false) (after : d < q+3*j.s.high)
    (stop : q ≤ e.u+3*j.s.high) : j.h x q ∉ j.L.L.bad := by
  rcases le_or_gt q (e.u-18*j.s.high+3*j.s.high) with before|later
  · have coord := Ten.in_I.mp point
    simp only [Bool.false_eq_true,ite_false] at coord
    exact dry x (by unfold Stage.reach;omega) q after before
  have fee : 18*j.s.high ≤ Fifteen.splitT Fifteen.paidIsland j.s.high := by
    have p : Fifteen.splitN Fifteen.paidIsland = 19668 := by decide
    have b : Twelve.p₂ = 2838 := rfl
    rw [Fifteen.splitT,tau,p,b,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  apply cap.1.2.1 x point q stop _
  have l : e.u-18*j.s.high < q := lt_of_le_of_lt le_self_add later
  exact (le_tsub_add.trans_lt (add_lt_add_left l _)).trans_le (add_le_add_right fee _)

/-- An earlier capture whose row never opened is a prior commitment. -/
theorem priorOf (cap : captures j.r j.h e.y e.u) (dry : j.clearBand e.y d (e.u-18*j.s.high))
    (paid : d+56000010*j.s.high ≤ c) (lead : e.u ≤ d+2*j.s.next.high)
    (before : c < e.u-18*j.s.high) (first : captures j.r j.h e.y c)
    (rows : ∀ q ∈ Set.Icc c (e.u-18*j.s.high), cohort j.r j.h e.y q) : Prior e := by
  have link : linkedDates j.r j.h e.y c e.u := by
    apply Nineteen.cohort.link (M:=j.M) first.1 j.ground.regular rfl rfl rfl j.ground.tests
    · intro q hq
      rcases le_total q (e.u-18*j.s.high) with a|a
      · exact rows q ⟨hq.1,a⟩
      refine (calm cap ?_ hq.2).1.cohort
      exact (le_tsub_add.trans (add_le_add_left a _)).trans
        (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
    rintro q hq r l k ⟨x,on,bad⟩
    have date : d+56000001*j.s.high ≤ c :=
      (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans paid
    have bound := lt_of_add_lt_add_right ((date.trans hq.1).trans_lt l)
    exact lateClean cap dry on (bound.trans_le le_self_add) (k.trans (add_le_add_left hq.2 _)) bad
  have cu : c < e.u := before.trans_le tsub_le_self
  obtain ⟨m,hm⟩ := grid_candidate _ _ _ j.gridline cap.1
  obtain ⟨l,hl⟩ := grid_candidate _ _ _ j.gridline first.1
  have lm : l < m := by rw [hm,hl] at cu;exact_mod_cast cu
  obtain ⟨n,rfl⟩ : ∃ n, m = n+1 := ⟨m-1,by omega⟩
  have eq : (n:Time)+1 = e.u := by rw [hm];push_cast;rfl
  have nu : (n:Time) ≤ e.u := le_self_add.trans eq.le
  have cn : c ≤ (n:Time) := by rw [hl];exact_mod_cast (show l ≤ n by omega)
  obtain ⟨r,cr,rn,near,cand⟩ := link n ⟨cn,nu⟩
  obtain ⟨r,rfl⟩ := grid_candidate _ _ _ j.gridline cand
  have some : (choices j.r j.h e.y ⌊(n:Time)⌋₊).Nonempty :=
    ⟨r,(in_choices _ _ _).mpr ⟨rn,near,cand⟩⟩
  have last := Nineteen.latest j.r j.h e.y j.gridline (n:Time) some
  let k : Time := ((choices j.r j.h e.y ⌊(n:Time)⌋₊).max' some : ℕ)
  change Nineteen.last j.r j.h e.y k n at last
  have rk : (r:Time) ≤ k := by
    by_contra! small
    exact last.2.2.2 r small rn cand
  have ck : c ≤ k := cr.trans rk
  have ku : k ≤ e.u := last.1.trans nu
  have sup : Nineteen.supported j.r j.h e.y c k := by
    refine ⟨first,ck,?_,fun q hq => link q ⟨hq.1,hq.2.trans ku⟩⟩
    exact ku.trans (lead.trans (add_le_add_left (le_self_add.trans paid) _))
  have any : (commits j.r j.h e.y k).Nonempty := ⟨l,(Nineteen.in_commits j.r j.h e.y).mpr (hl ▸ sup)⟩
  refine ⟨n,k,((commits j.r j.h e.y k).max' any : ℕ),eq,last,
    (Nineteen.in_commits j.r j.h e.y).mp (Finset.max'_mem _ any),?_⟩
  intro w late bad
  obtain ⟨b,rfl⟩ := grid_candidate _ _ _ j.gridline bad.1.1
  exact late.not_ge (Nat.cast_le.mpr (Finset.le_max' _ b ((Nineteen.in_commits j.r j.h e.y).mpr bad)))

/-- Every rail outside the scar survives from the clean cut to the reading. -/
theorem keep (cap : captures j.r j.h e.y e.u) (dry : j.clearBand e.y d (e.u-18*j.s.high))
    (floor : d+10*j.s.high ≤ e.u-18*j.s.high) (on : i < j.s.Q)
    (_ : Fourteen.guard j.M j.h (Nineteen.place j.s e.y i) e.u true) (B : Bool) :
    (Caller.bank (Ribbon.receiver305 g).frame j.n (j.h (Nineteen.place j.s e.y i) e.u)).narrow
      (Slot.box Slot.util B) =
    (Caller.bank (Ribbon.receiver305 g).frame j.n
      (j.h (Nineteen.place j.s e.y i) (e.u-18*j.s.high))).narrow (Slot.box Slot.util B) := by
  let A := Ribbon.receiver305 g
  let x := Nineteen.place j.s e.y i
  let a := e.u-18*j.s.high
  have pos := Damage.positive j.s
  have cut : e.u ≤ a+18*j.s.high := le_tsub_add
  have guard (v : Time) (start : a ≤ v) (finish : v ≤ e.u) : Fourteen.guard j.M j.h x v true := by
    apply Fourteen.cover
    rintro t low high ⟨z,side,bad⟩
    change v < t+4*j.s.high at low
    change t ≤ v+3*j.s.high at high
    have span : |z-x| ≤ 5*(j.s.B:ℤ) := by
      rw [Ten.in_I] at side
      simp only [ite_true,show j.M.B = j.s.B from rfl] at side
      rw [abs_eq_max_neg]
      omega
    have point : z ∈ Ten.I j.s.next.B e.y false :=
      test_band on (y:=x) (by simp [x]) span
    refine lateClean cap dry point ?_ (high.trans (add_le_add_left finish _)) bad
    have s := floor.trans start
    rify at s low pos ⊢;linarith only [s,low,pos]
  have member (v : Time) (lo : e.u ≤ v+200*j.s.high) (hi : v ≤ e.u) :
      (j.data x v).kind = .member ∧ (j.data x v).core.val.age.val < j.s.compute := by
    obtain ⟨row,low⟩ := calm cap lo hi
    have middle : j.s.Q/2 < j.s.Q := by have := (stages j.s).1;omega
    have near := pitch_distance (n:=j.s.Q) row.2.1 middle i on (by omega) (by omega)
    refine ⟨(row.2.2 i on).2,?_⟩
    change (j.data x v).core.val.age.val ≤ _ at near
    change 4*(stateRow j.r j.h e.y v (j.s.Q/2)).age.val ≤ 3*j.s.Q at low
    have cost : 2*j.s.Q < j.s.compute := by
      have large : 400000000 ≤ j.s.plan.R :=
        Stage.Pending.room_of_width j.s (Ribbon.receiver305 g).margins.smallGap
      have q := WorkBand.compute j.s large
      have := (stages j.s).1
      omega
    omega
  let rail := fun z : j.L.S => (Caller.bank A.frame j.n z).narrow (Slot.box Slot.util B)
  suffices final : rail (j.h x e.u) = rail (j.h x a) from final
  by_contra lost
  obtain ⟨t,after,finish,fired,fail,good⟩ := Seventeen.firstExit
    (x:=x) (P:=fun z => rail z = rail (j.h x a)) j.ground.regular.right j.ground.regular.finite
    (tsub_le_self : a ≤ e.u) rfl lost
  obtain ⟨z,atZ,interval,_⟩ := Thirteen.prior j.ground.regular.finite (zero_le.trans_lt after) fired
  have eq : j.h x (max a z) = j.h x z :=
    throughout j.ground.regular.right interval (le_max_right _ _) (max_lt after interval.1)
  have prev : rail (j.h x z) = rail (j.h x a) := eq ▸ good _ (le_max_left _ _) (max_lt after interval.1)
  have old := member (max a z) (cut.trans ((add_le_add_right
      (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans (add_le_add_left (le_max_left _ _) _)))
    ((max_lt after interval.1).le.trans finish)
  have occupied : j.M.L.present (j.h x z) := (A.design.present _ _).mpr (by
    change (j.cell (j.h x z)).2.kind ≠ .vac
    rw [←eq]
    change (j.data x (max a z)).kind ≠ .vac
    rw [old.1];decide)
  obtain ⟨q,zq,lag,short,same,call⟩ := observation j.ground.tests j.ground.regular.right
    j.ground.regular.finite atZ interval occupied (guard t after.le finish)
  change j.h x q = j.h x z at same
  have qt : q < t := (lt_add_of_pos_right _ (div_pos j.M.P.pos (by norm_num) :
    0 < j.M.P.lower/4)).trans_le lag
  have read : PhysicalRead j.A x q t := by
    refine ⟨qt,short,call,fun _ l r => (throughout j.ground.regular.right interval
      (zq.le.trans l) r).trans same.symm,?_⟩
    exact fun j p z q => z.not_ge (interval.2.2 j (zq.trans p) q)
  have back : e.u ≤ q+200*j.s.high := by
    change t < q+j.s.high at short
    rify at cut after short pos ⊢;linarith only [cut,after,short,pos]
  have seen := member q back (qt.le.trans finish)
  have now := member t (cut.trans ((add_le_add_right
      (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans (add_le_add_left after.le _))) finish
  apply fail
  exact (savedStep (a:=A) read (fun v => Kind.noConfusion (seen.1.symm.trans v))
    (fun v => Kind.noConfusion (now.1.symm.trans v))
    (.inr (.inr seen)) B).trans ((congrArg rail same).trans prev)

/-- Port of the lab's `Letters.digits` to an arbitrary window. -/
theorem digits (ink : Letters (g:=g) j e.y e.u dye scar) :
    conforms (s:=j.s) (Ribbon.receiver305 g).scale scar (oldAt e) := by
  let A := Ribbon.receiver305 g
  refine ⟨Ribbon.padded j.s A.degree (asleep j.s dye),?_⟩
  intro f away
  funext k
  let i := Caller.offset j.s f k
  have on : i < j.s.Q := Scalar.inside (s:=j.s) A.scale f k
  have eq := Caller.link A.frame j.n (Nineteen.block j.s j.L j.h e.y e.u) i on
    (Slot.box Slot.util (Scalar.rail j.s f))
  have done := eq.trans (ink f away k)
  have width := Height.width j.s A.scale
  dsimp only [Ribbon.wordAt]
  rw [show RS.width (degree j.s A.degree)*f.val = 54*j.s.P*f.val from congrArg (· * f.val) width]
  by_cases l : f.val < checks j.s
  · rw [ite_eq_left l]
    erw [Scalar.rail,decide_eq_false (not_not.mpr l)] at done
    exact done
  rw [ite_eq_right l]
  erw [Scalar.rail,decide_eq_true l] at done
  exact done

/-- **A strike soon after a first reading.** One mask covers it, and outside the mask every rail
still holds one full print. -/
theorem bornLetters (init : j.startBirth) (h : Struck e y t) (s : Six.Schedule e)
    (cap : captures j.r j.h e.y e.u) (fresh : ¬Prior e) :
    ∃ dye scar, Shield e s scar ∧ Letters (g:=g) j e.y e.u dye scar := by
  have pos := Damage.positive j.s
  have floor := big init h cap
  have back : e.u-18*j.s.high+18*j.s.high = e.u := tsub_add_cancel_of_le
    ((mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans floor)
  have low : Nineteen.settled j.r j.h e.y (e.u-18*j.s.high) := by
    intro q hq near
    apply calm cap _ (hq.trans tsub_le_self)
    rify at back near pos ⊢;linarith only [back,near,pos]
  obtain ⟨d,p,lead,due,entry,room⟩ := h.entry init cap low.now.1.cohort
  rcases entry.split init low room with recent|⟨c,pc,ct,stamp,rows⟩
  · obtain ⟨dye,ink⟩ := recent.letters low.now.1.cohort
    obtain ⟨scar,shield,quiet⟩ := commonSpace e s cap
    refine ⟨dye,scar,shield,?_⟩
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

theorem born (init : j.startBirth) (h : Struck e y t) (s : Six.Schedule e)
    (cap : captures j.r j.h e.y e.u) : Born e s := by
  intro _ fresh
  obtain ⟨_,scar,shield,ink⟩ := bornLetters init h s cap fresh
  exact ⟨scar,shield,digits ink⟩

/-- **The repeated read, reading side, with no case left.** -/
theorem repeat_reads (init : j.startBirth) {p : j.Pending} {u v : Time} {q : j.RecoveryWindow}
    (h : Cradle.Glass.Thrust.Reread p u z w v q) :
    ∃ s : Six.Schedule q, ∃ skip : Fin 3, ∀ r, r ≠ skip →
      ∃ f : Record q r, fitsSix q s r f ∧ 
        f.home = Nineteen.letter j.r.tracks (Nineteen.block j.s j.L j.h p.y u) := by
  have old := h.pair.repeated.old
  have cap : captures j.r j.h q.y q.u := by rw [h.place,h.first];exact old.1.1
  have uz : q.u ≤ z := by rw [h.first];exact h.pair.repeated.past.le
  have zv : z ≤ q.v := by rw [h.last];exact h.pair.repeated.step.le
  have soon : z ≤ q.u+2*j.s.next.high := by rw [h.first];exact old.1.2.2.1
  obtain ⟨s,top⟩ := plan init cap uz zv (by rw [h.place];exact h.pair.high)
    (by rw [h.place];exact h.pair.repeated.late)
  refine ⟨s,?_⟩
  obtain ⟨skip,good⟩ := records s
  refine ⟨skip,fun r ne => ?_⟩
  obtain ⟨f,ok⟩ := good r ne
  have case : Born q s := by
    intro late prior
    have strike := late
    unfold NotEarly at strike
    push Not at strike
    obtain ⟨t,⟨after,y,hit⟩,limit⟩ := strike
    have wet : Struck q y t := ⟨after,limit.trans (add_le_add_left
      (((s.compute 0).right.hi.le.trans top).trans soon) _),hit⟩
    exact born init wet s cap late prior
  refine ⟨f,ok,(home init cap s top soon case f ok).trans ?_⟩
  rw [h.place,h.first]

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any

#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any.repeat_reads
