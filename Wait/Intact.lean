module

public import Wait.Turned
public import Wait.Late

/-! CLAUDE_1, 22 December 2026. §17.5. A late strike on an intact row is excluded: the row
that follows it is captured, against the record of the last capture. -/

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
variable {g : Goal} {j : MachineStage g} {o : ℤ} {a b t v u w r p q z d s c E T A o' d₀ w₀ a₀ : Time}
    {i k n m l N M : ℕ}

/-- A whole row whose site k is well past the cut and well before the next. -/
theorem far_of (row : members j.r j.h o A) (on : k < j.s.Q)
    (lo : 11000000000*j.s.Q ≤ posAge j (pitch j o k) A)
    (hi : posAge j (pitch j o k) A+2000000000000*j.s.Q ≤ j.s.U) : Far j o A := by
  intro i inside
  have site := (bulk inside).site
  have one := pitch_distance (n:=j.s.Q) row.2.1 on _ site (by omega) (by omega)
  have two := pitch_distance (n:=j.s.Q) row.2.1 site _ on (by omega) (by omega)
  change posAge j (pitch j o i) A ≤ posAge j (pitch j o k) A+_ at one
  change posAge j (pitch j o k) A ≤ posAge j (pitch j o i) A+_ at two
  refine ⟨Sprout.stamped row.cohort site,?_,by omega⟩
  change _ ≤ min (posAge j (pitch j o i) A) (j.s.U-posAge j (pitch j o i) A)
  unfold Pace.threshold
  omega

theorem row_run (rows : ∀ t ∈ Set.Icc a s, members j.r j.h o t) (safe : j.pitchGuard o a s)
    (on : k < j.s.Q) (ab : a ≤ b) (bt : b ≤ t) (ts : t ≤ s) :
    MemberRun j.A (pitch j o k) b t :=
  ⟨j.ground,bt,fun z h => ((rows z ⟨ab.trans h.1,h.2.trans ts⟩).2.2 k on).2,
    fun z h => safe k on z ⟨ab.trans h.1,h.2.trans ts⟩⟩

/-- A date for the capture theorem, not far after the strike. -/
theorem Strip.pick (f : Strip j o d w s) (rows : ∀ t ∈ Set.Icc a s, members j.r j.h o t)
    (safe : j.pitchGuard o a s) (calm : ∀ t ∈ Set.Icc T s, posAge j (pitch j o k) t < j.s.U-1) (on : k < j.s.Q)
    (wN : w ≤ T) (aA : a ≤ T) (As : T ≤ s)
    (young : posAge j (pitch j o k) T+3000000000000*j.s.Q ≤ j.s.U)
    (grown : 11000000000*j.s.Q ≤ posAge j (pitch j o k) s) :
    ∃ A, T ≤ A ∧ A ≤ s ∧ A ≤ T+4*length j.s ∧ Far j o A := by
  have wide := Debit.broadWidth j
  have big := large j
  by_cases ready : 11000000000*j.s.Q ≤ posAge j (pitch j o k) T
  · exact ⟨T,le_rfl,As,le_self_add,far_of (rows T ⟨aA,As⟩) on ready (by omega)⟩
  have start : ¬11000000000*j.s.Q ≤ (j.r.state (j.h (pitch j o k) T)).age.val := ready
  obtain ⟨A,TA,A_s,sw,off,before⟩ := Seventeen.firstExit j.ground.regular.right
    j.ground.regular.finite (P:=fun y => ¬11000000000*j.s.Q ≤ (j.r.state y).age.val) As start
    (not_not.mpr grown)
  have pos := Damage.positive j.s
  have hit : 11000000000*j.s.Q ≤ posAge j (pitch j o k) A := not_not.mp off
  rcases le_total A (T+4*length j.s) with near|late
  · let x := max T (A-j.s.high)
    have Tx : T ≤ x := le_max_left _ _
    have xA : x < A := max_lt TA (tsub_lt_self (zero_le.trans_lt TA) pos)
    have run := row_run (k:=k) rows safe on (aA.trans Tx) xA.le A_s
    have small := before x Tx xA
    change ¬_ ≤ posAge j (pitch j o k) x at small
    have cap : A ≤ x+(1:ℕ)*j.s.high := by
      rw [Nat.cast_one,one_mul]
      exact tsub_le_iff_right.mp (le_max_right _ _)
    have up := j.body_drift run cap
      (fun t h => calm t ⟨Tx.trans h.1,h.2.trans A_s⟩)
    change posAge j (pitch j o k) A ≤ posAge j (pitch j o k) x+2*1+2 at up
    exact ⟨A,TA.le,A_s,near,far_of (rows A ⟨aA.trans TA.le,A_s⟩) on hit (by omega)⟩
  obtain ⟨z,lo,hi,_,heat⟩ := f.peak wN ((late.trans A_s))
  have zA : z < A := by
    have := positive j
    refine lt_of_le_of_lt hi (lt_of_lt_of_le ?_ late)
    unfold length
    rify at this ⊢; linarith only [this]
  have Tz : T ≤ z := le_self_add.trans lo
  refine ⟨z,Tz,zA.le.trans A_s,hi.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le)),?_⟩
  have row := rows z ⟨aA.trans Tz,zA.le.trans A_s⟩
  have small := before z Tz zA
  change ¬_ ≤ posAge j (pitch j o k) z at small
  intro i inside
  have site := (bulk inside).site
  have one := pitch_distance (n:=j.s.Q) row.2.1 on _ site (by omega) (by omega)
  change posAge j (pitch j o i) z ≤ posAge j (pitch j o k) z+_ at one
  exact ⟨Sprout.stamped row.cohort site,heat i site,by omega⟩

theorem bridge_eq (s : Level) : (bridgeLimit s:Time)*s.high = 10000000000000*halfRead s := by
  unfold bridgeLimit halfRead
  push_cast
  ring

/-- **A late strike on an intact row is impossible.** The row before it was whole and away
from its cut; the row after it cannot be young and then grow, for it would be captured. -/
theorem recaptured (init : j.startBirth) {e : j.Pending} (d : e.Record e.v w v)
    (band : j.protectedBand e.y e.a (leadIn j.s w) e.v) (cost : 3*j.s.high ≤ w)
    (n : e.NearCut w t b u)
    (a1 : leadIn j.s w+j.s.high ≤ a₀) (a2 : a₀+2*j.s.high ≤ b) (clear : Clear j e.y a₀ b)
    (ua : u+j.s.high ≤ a) (sv : s ≤ e.v)
    (room : a+1344*halfRead j.s ≤ s) (run : e.interval a s k)
    (young : posAge j (pitch j e.y k) (EarlyStrip.margin j a)+bridgeLimit j.s ≤ j.s.U)
    (grown : bridgeLimit j.s < posAge j (pitch j e.y k) s) : False := by
  have wide := Debit.broadWidth j
  have big := large j
  have pos := Damage.positive j.s
  have unit := Shoulder.unit j
  have half : 100000000000000000000000000000000*j.s.high ≤ halfRead j.s := by
    unfold halfRead
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast wide) zero_le
  have next := Stage.passage_room j.s (Assembly.receiver.room g)
  have mid : j.s.Q/2 < j.s.Q := by omega
  have fund := Sprout.funds j
  have lead : leadIn j.s w+3*j.s.high = w := tsub_add_cancel_of_le cost
  have seed : seedAt j.s w = leadIn j.s w+j.s.high := rfl
  have wt : w ≤ t := n.prefixRow.2.1.1
  have tb : t ≤ b := n.prefixRow.1
  have bu := n.jump
  have ub := n.close
  -- the row before the strike
  have old := e.body fund n.prefixRow.2.1.2
  have risk := n.risk
  unfold Stage.Pending.reserveAt at risk
  have sw : seedAt j.s w ≤ w := by
    rw [seed]; rify at lead pos ⊢; linarith only [lead,pos]
  have sw' : seedAt j.s w+j.s.high ≤ w := by
    rw [seed]; rify at lead pos ⊢; linarith only [lead,pos]
  have step (x : Time) (m : ℕ) (wx : w ≤ x) (xt : x ≤ t) (short : t ≤ x+(m:Time)*j.s.high) :
      (stateRow j.r j.h e.y t (j.s.Q/2)).age.val ≤
        (stateRow j.r j.h e.y x (j.s.Q/2)).age.val+2*m+2 := by
    exact j.body_drift (row_run (k:=j.s.Q/2) old.rows old.safe mid (sw.trans wx) xt le_rfl) short
      (fun z h => (old.before_cut mid (sw'.trans (wx.trans h.1)) h.2).2)
  have low : 4*(stateRow j.r j.h e.y w (j.s.Q/2)).age.val ≤ 3*j.s.Q :=
    (d.word.1.1.2.1 w le_rfl le_self_add).2
  have far : w+halfRead j.s < t := by
    by_contra! near
    have := step w j.s.Q le_rfl wt near
    omega
  obtain ⟨M,rfl⟩ : ∃ M, M = ⌊t⌋₊ := ⟨_,rfl⟩
  have Mt : ((⌊t⌋₊:ℕ):Time) ≤ t := Nat.floor_le zero_le
  have tM : t < ((⌊t⌋₊:ℕ):Time)+1 := Nat.lt_floor_add_one t
  have wM : w+57040*j.s.high+20000000000*j.s.high ≤ ((⌊t⌋₊:ℕ):Time) := by
    rify at far tM unit half pos ⊢; linarith only [far,tM,unit,half,pos]
  have wM' : w ≤ ((⌊t⌋₊:ℕ):Time) := le_self_add.trans (le_self_add.trans wM)
  have rowM := old.rows _ ⟨sw.trans wM',Mt⟩
  have oldM : j.s.U ≤ (stateRow j.r j.h e.y (⌊t⌋₊:ℕ) (j.s.Q/2)).age.val+4003*j.s.Q := by
    have := step _ 1 wM' Mt (by
      rw [Nat.cast_one,one_mul]; exact tM.le.trans (add_le_add le_rfl unit))
    omega
  have link := d.linked
  have bv : b ≤ e.v := bu.trans ((le_self_add.trans ua).trans
    ((le_self_add.trans room).trans sv))
  have us : u ≤ s := (le_self_add.trans ua).trans (le_self_add.trans room)
  have bodyB := (clear b ⟨le_self_add.trans a2,le_rfl⟩).1
  have lookEarly : leadIn j.s w+12*j.s.high ≤ w+9*j.s.high := by
    rify at lead ⊢; linarith only [lead]
  have g₀ := Strip.start init n.clear lookEarly
    (old.rows (w+9*j.s.high) ⟨sw.trans le_self_add,by
      rify at far half pos ⊢; linarith only [far,half,pos]⟩).cohort link le_self_add bv bodyB.cohort
  -- the row after it
  have after := e.body fund run
  have dry : j.clearBand e.y u s := fun z m x l r => n.tail z m x l (r.trans (add_le_add_left sv _))
  have f := Strip.soon init e band a1 a2 (fun z h => (clear z h).1)
    (fun z h k on => by have := (clear z h).2 k on; omega) bu ub dry
    (fun z h => link z ⟨h.1,h.2.trans sv⟩) (wt.trans (tb.trans bu)) sv (by
      rify at ua room half pos ⊢; linarith only [ua,room,half,pos]) (after.rows s
        ⟨le_self_add.trans room,le_rfl⟩).cohort
  obtain ⟨N,rfl⟩ : ∃ N, N = ⌈u+60000000*j.s.high+25000000000*j.s.high⌉₊ := ⟨_,rfl⟩
  have Nlo := Nat.le_ceil (u+60000000*j.s.high+25000000000*j.s.high)
  have Nhi := Nat.ceil_lt_add_one (a:=u+60000000*j.s.high+25000000000*j.s.high) zero_le
  have Ns : ((⌈u+60000000*j.s.high+25000000000*j.s.high⌉₊:ℕ):Time) ≤ s := by
    rify at Nhi ua room half unit pos ⊢; linarith only [Nhi,ua,room,half,unit,pos]
  have both : Across j e.y e.a e.v (leadIn j.s w) a₀ b u (u+60000000*j.s.high) s
      ⌈u+60000000*j.s.high+25000000000*j.s.high⌉₊ :=
    ⟨f,band,a1,a2,clear,bu.trans le_self_add,Nlo,by
      rify at Nhi ub unit pos ⊢; linarith only [Nhi,ub,unit,pos],Ns,Ns.trans sv⟩
  let T := max (EarlyStrip.margin j a)
    (((⌈u+60000000*j.s.high+25000000000*j.s.high⌉₊:ℕ):Time)+100000000000000000*j.s.high)
  have aT : EarlyStrip.margin j a ≤ T := le_max_left _ _
  have NT : ((⌈u+60000000*j.s.high+25000000000*j.s.high⌉₊:ℕ):Time)+100000000000000000*j.s.high ≤ T :=
    le_max_right _ _
  have hi : T ≤ EarlyStrip.margin j a+((200000000000000000:ℕ):Time)*j.s.high := by
    refine max_le le_self_add ?_
    unfold EarlyStrip.margin
    push_cast
    rify at Nhi ua unit pos ⊢; linarith only [Nhi,ua,unit,pos]
  have aa : a ≤ T := le_trans (by unfold EarlyStrip.margin; exact le_self_add) aT
  have aH : a+j.s.high ≤ T := le_trans (by
    unfold EarlyStrip.margin
    exact add_le_add le_rfl (by nth_rewrite 1 [← one_mul j.s.high]
                                exact mul_le_mul_of_nonneg_right (by norm_num) zero_le)) aT
  have Ts : T ≤ s := by
    unfold EarlyStrip.margin at hi
    push_cast at hi
    rify at hi room half pos ⊢; linarith only [hi,room,half,pos]
  have on : k < j.s.Q := Nat.lt_of_succ_lt run.2.2.2.1
  have calm : ∀ z ∈ Set.Icc (EarlyStrip.margin j a) s, posAge j (pitch j e.y k) z < j.s.U-1 := by
    intro z h
    refine (after.before_cut on ?_ h.2).2
    refine le_trans ?_ h.1
    unfold EarlyStrip.margin
    exact add_le_add le_rfl (by nth_rewrite 1 [← one_mul j.s.high]
                                exact mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  have climb := j.body_drift (row_run (k:=k) after.rows after.safe on
    (by unfold EarlyStrip.margin; exact le_self_add) aT Ts) hi
    (fun z h => calm z ⟨h.1,h.2.trans Ts⟩)
  change posAge j (pitch j e.y k) T ≤ posAge j (pitch j e.y k) (EarlyStrip.margin j a)+_+2 at climb
  unfold bridgeLimit at young grown
  obtain ⟨A,TA,As,close,good⟩ := f.pick after.rows after.safe
    (fun z h => calm z ⟨aT.trans h.1,h.2⟩) on
    (by rify at Nlo NT pos ⊢; linarith only [Nlo,NT,pos]) aa Ts
    (by omega) (by omega)
  have reach := n.prefixRow.2.2.1.limit
  rw [bridge_eq] at reach
  by_cases long : u+60000000*j.s.high+j.s.next.high ≤
      s+1000000000000000000000000000000*halfRead j.s
  · obtain ⟨p,wp,ps,got⟩ := f.capture long
    exact d.no_new (((wt.trans (tb.trans bu)).trans le_self_add).trans_lt wp) (ps.le.trans sv) got
  have near : A+j.s.high ≤ ((⌊t⌋₊:ℕ):Time)+j.s.next.high := by
    push Not at long
    rify at As long ub reach tM half unit pos ⊢
    linarith only [As,long,ub,reach,tM,half,unit,pos]
  obtain ⟨c,Mc,cA,got⟩ := both.captured g₀ (by
      rify at wM ⊢; linarith only [wM]) (Mt.trans tb) rowM oldM (NT.trans TA) As good near
  refine d.no_new ?_ (cA.trans (As.trans sv)) got
  rify at wM Mc pos ⊢; linarith only [wM,Mc,pos]

/-- What a late strike on an intact row can still leave: no opened row at all, or a row
that is still in the last ten trillion colony widths of its period and disagrees. -/
def lastRest (e : j.Pending) (u : Time) : Prop :=
  e.dim (max u e.u) ∨ ∃ a k s, max u e.u+j.s.high ≤ a ∧ e.splitVote a s k ∧
    j.s.U < posAge j (pitch j e.y k) (EarlyStrip.margin j a)+bridgeLimit j.s

theorem intact_rest (init : j.startBirth) {e : j.Pending} (d : e.Record e.v w v)
    (band : j.protectedBand e.y e.a (leadIn j.s w) e.v) (cost : 3*j.s.high ≤ w)
    (debt : e.unresolved) (early : e.roomAt w) (n : e.NearCut w t b u)
    (a1 : leadIn j.s w+j.s.high ≤ a₀) (a2 : a₀+2*j.s.high ≤ b) (clear : Clear j e.y a₀ b) :
    lastRest e u := by
  have wide := Debit.broadWidth j
  have big := large j
  have whole : (1344*j.s.Q:Time)*j.s.high = 1344*halfRead j.s := by unfold halfRead; ring
  rcases d.late_rest (Sprout.funds j) (Assembly.receiver.room g) debt cost early n with
    h|⟨a,k,lo,hi,seed,⟨s,split⟩|⟨eu,s,sv,paid,run,room,over⟩⟩
  · exact .inl h
  · refine .inr ⟨a,k,s,lo,split,?_⟩
    by_contra! young
    obtain ⟨sv,run,room,ripe,_⟩ := split
    refine recaptured init d band cost n a1 a2 clear
      ((add_le_add (le_max_left _ _) le_rfl).trans lo) sv ?_ run young ?_
    · refine le_trans (add_le_add le_rfl ?_) room
      rw [← whole]
      apply mul_le_mul_of_nonneg_right _ zero_le
      unfold Stage.lead
      push_cast
      exact le_add_self
    unfold belowAt at ripe
    change ¬posAge j (pitch j e.y k) s+j.s.Q < j.s.U at ripe
    unfold bridgeLimit
    omega
  exfalso
  refine recaptured init d band cost n a1 a2 clear
    ((add_le_add (le_max_left _ _) le_rfl).trans lo) sv (by rw [← whole]; exact room) run ?_ over.2
  have top : (stateRow j.r j.h e.y t (j.s.Q/2)).age.val < j.s.U := Fin.isLt _
  have := over.1
  change posAge j (pitch j e.y k) (EarlyStrip.margin j a)+_ < _ at this
  omega

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust

#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.Strip.pick
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.recaptured
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.intact_rest
