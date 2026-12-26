module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.WorkBandAllJobsRetire
public import Soundings23.Bare
public import Wait.WindowPast
public import Gacs.Paper.Frontier.BankHold
public import Gacs.Paper.Frontier.WorkBandActive

/-! CLAUDE_1, 22 December 2026. Generalized from the lab's files named above each section, with
the task's completed window replaced by any recovery window and its first capture as an input. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any
noncomputable section


/-! DuetSparseGoal · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Duet -/
section
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}
open Legal Live.Parity
open MailTime MailTime.Preserve
/-- Keep only those columns whose actual Hold write must still
arrive at capture. The other columns can be completely lost. -/
def Carried (e : j.RecoveryWindow) (b : Time) (scar : Fin 2 → ℕ) : Prop :=
  ∀ f : Scalar.Symbols j.s, Twenty.outside scar f.val →
    ∀ k : Scalar.Bits j.s (Ribbon.receiver305 g).degree,
    let i := Caller.offset j.s f k
    Caller.Protected (Ribbon.receiver305 g) j (Nineteen.place j.s e.y i) b e.u ∧
    j.s.growing ≤ (stateRow j.r j.h e.y b i).age.val

/-- The same proof works whenever the late Hold bank is the
encoding of arbitrary bits outside this one common mask. -/
def LateBank (e : j.RecoveryWindow) (b : Time) (scar : Fin 2 → ℕ) :=
  let A := Ribbon.receiver305 g
  ∃ bits, ∀ f : Scalar.Symbols j.s, Twenty.outside scar f.val →
    ∀ k : Scalar.Bits j.s A.degree,
    Caller.held A j (Caller.Field.atPitch A j e.y b (Caller.offset j.s f k))
      (Scalar.rail j.s f) = Caller.Field.encoded j.s A.scale bits f k

def LateWriter : Prop :=
  ∀ {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} (e : j.RecoveryWindow)
    {b : Time} {scar : Fin 2 → ℕ}, captures j.r j.h e.y e.u → LateBank e b scar → Carried e b scar →
    conforms (s:=j.s) (Ribbon.receiver305 g).scale scar
      (scanAt (Ribbon.receiver305 g) j e.y e.u)

end

/-! DuetLateWriter · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Duet -/
section
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}
open Legal Live.Parity
/-- Transfer an arbitrary encoded late Hold through the actual
member calls. Only unmasked sites must survive. -/
theorem lateWriter : LateWriter := by
  intro g j e b scar cap bank trace
  let A := Ribbon.receiver305 g
  obtain ⟨bits,ready⟩ := bank
  refine ⟨bits,?_⟩
  intro f away
  funext k
  let i := Caller.offset j.s f k
  have on : i < j.s.Q := Scalar.inside (s:=j.s) A.scale f k
  obtain ⟨alive,age⟩ := trace f away k
  have after := Caller.deliverHold A j alive age (Caller.young A j cap on) (Scalar.rail j.s f)
  have eq := Caller.link A.frame j.n (Nineteen.block j.s j.L j.h e.y e.u) i on
    (Slot.box Slot.util (Scalar.rail j.s f))
  have done := eq.trans (after.trans (ready f away k))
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

end


/-! DuetLinkedGoal · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Duet -/
section
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}
open Legal Live.Parity
variable {s : Six.Schedule e} {d f : ℕ}
variable {scar : Fin 2 → ℕ}
open Seventeen.Locus Gap15 Cradle.Splice
structure Linked (e : j.RecoveryWindow) (w z : Time) : Prop where
  cap : captures j.r j.h e.y e.u
  order : e.u ≤ e.v
  prev : captures j.r j.h e.y w
  step : w < z
  next : z < e.u
  late : highRow j.r j.h e.y z
  full : members j.r j.h e.y z
  linked : linkedDates j.r j.h e.y w e.u
  gap : ∀ v, w < v → v < e.u → ¬captures j.r j.h e.y v
  lag : e.u < w+2*j.s.next.high + (Nineteen.lookback j.s:Time)+1

end

/-! DuetOpenPitch · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Duet -/
section
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}
open Legal Live.Parity
variable {s : Six.Schedule e} {d f : ℕ}
variable {scar : Fin 2 → ℕ}
open Seventeen.Locus Gap15 Cradle.Splice
theorem openPitch (e : j.RecoveryWindow) (s : Six.Schedule e) :
    ∃ i : ℕ, j.s.Q/2 ≤ i ∧ i ≤ j.s.Q/2 + 400 ∧ Stage.inside j.s i 108 ∧
      ∀ k, Stage.around i 108 k → Fourteen.guard j.M j.h (Nineteen.place j.s e.y k) e.u true := by
  have huge := s.above.core.size
  obtain ⟨z,all⟩ := Curtain.cover e
  let i := if z ≤ j.s.Q/2+108 then j.s.Q/2+400 else j.s.Q/2
  have mid : Stage.inside j.s i 108 := by unfold Stage.inside i;split <;> omega
  refine ⟨i,by unfold i;split <;> omega,by unfold i;split <;> omega,mid,?_⟩
  intro k near
  by_contra bad
  obtain ⟨l,h⟩ := all k ⟨(Stage.around.inner mid near).2.trans' (Nat.lt_succ_self k),
    e.u,⟨le_rfl,s.above.date.1.trans s.above.date.2⟩,bad⟩
  unfold Stage.around i at near
  split at near <;> omega

theorem shieldBack {w : Time} (e : j.RecoveryWindow) (cap : captures j.r j.h e.y e.u)
    (dry : j.clearBand e.y (leadIn j.s w) (e.u-18*j.s.high))
    (on : i < j.s.Q) (clear : Fourteen.guard j.M j.h (Nineteen.place j.s e.y i) e.u true)
    (start : seedAt j.s w ≤ v) (finish : v ≤ e.u) :
    Fourteen.guard j.M j.h (Nineteen.place j.s e.y i) v true := by
  apply Fourteen.cover
  rintro t low high ⟨z,side,bad⟩
  change v < t+4*j.s.high at low
  change t ≤ v+3*j.s.high at high
  have span : |z-Nineteen.place j.s e.y i| ≤ 5*(j.s.B:ℤ) := by
    rw [Ten.in_I] at side
    simp only [ite_true,show j.M.B = j.s.B from rfl] at side
    rw [abs_eq_max_neg]
    omega
  have point : z ∈ Ten.I j.s.next.B e.y false :=
    test_band on (y:=Nineteen.place j.s e.y i) (by simp) span
  rcases le_or_gt t (e.u-18*j.s.high+3*j.s.high) with before|after
  · have coord := Ten.in_I.mp point
    simp only [Bool.false_eq_true,ite_false] at coord
    apply dry z (by unfold Stage.reach;omega) t _ before bad
    unfold seedAt at start
    rify at low start ⊢;linarith only [low,start]
  by_cases dt : t ≤ e.u
  · have fee : 18*j.s.high ≤ Fifteen.splitT Fifteen.paidIsland j.s.high := by
      have p : Fifteen.splitN Fifteen.paidIsland = 19668 := by decide
      have b : Twelve.p₂ = 2838 := rfl
      rw [Fifteen.splitT,tau,p,b,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
    apply cap.1.2.1 z point t (dt.trans le_self_add) _ bad
    have l : e.u-18*j.s.high < t := lt_of_le_of_lt le_self_add after
    exact lt_of_le_of_lt le_tsub_add (add_lt_add_left l _ ) |>.trans_le (add_le_add_right fee _)
  exact clear e.u le_rfl le_self_add t
    ⟨(not_le.mp dt).trans_le le_self_add,high.trans (add_le_add_left finish _)⟩ ⟨z,side,bad⟩

end

/-! DuetCross · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Duet -/
section
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}
open Legal Live.Parity
variable {s : Six.Schedule e} {d f : ℕ}
variable {scar : Fin 2 → ℕ}
open Seventeen.Locus Gap15 Cradle.Splice
/-- A known high row cannot be preceded by young central rows as
recently as eighteen dwells ago. A column outside the actual island
would have to gain a quarter-colony of age during those few dwells. -/
theorem Linked.highBefore {w z c : Time} (l : Linked e w z)
    (s : Six.Schedule e) (start : 3*j.s.high ≤ w)
    (dry : j.clearBand e.y (leadIn j.s w) (e.u-18*j.s.high))
    (past : w ≤ c) (before : c ≤ z) (short : z ≤ c+18*j.s.high)
    (low : ∀ t ∈ Set.Icc (seedAt j.s w) c,
      members j.r j.h e.y t ∧ j.belowAt e.y (j.s.Q/2) t) : False := by
  have room := room_of_width j.s (Assembly.receiver.room g)
  have sz := s.above.core.size
  have centre : j.s.Q/2 < j.s.Q := by omega
  have seed := seed_date start
  have warm := seed.le.trans past
  have begin₀ := le_self_add.trans warm
  obtain ⟨i,left,right,mid,free⟩ := openPitch e s
  have clear : j.cleanStrip e.y i 108 (seedAt j.s w) z := by
    intro k h t date
    exact shieldBack e l.cap dry (Nat.lt_of_succ_lt (Stage.around.inner mid h).2) (free k h)
      date.1 (date.2.trans l.next.le)
  have cost : z ≤ c+108*(j.s.low/4) := by
    have rate := (limits j.s).2.2.2.2
    rify at short rate ⊢
    linarith only [rate,short]
  have results := Stage.reserve_cone (j:=j) (o:=e.y) (m:=0) (n:=108)
    (Gap15.affordable room) mid (b:=c) warm
    (fun t date => ⟨(low t date).1,fun k h => by
      have on := Nat.lt_of_succ_lt (Stage.around.inner mid h).2
      have small := (low t date).2
      have dist := pitch_distance (s:=j.s) (n:=508) (low t date).1.2.1 centre k on
        (by unfold Stage.around at h;omega) (by unfold Stage.around at h;omega)
      unfold belowAt at small
      omega⟩)
    clear before (by rw [Nat.cast_ofNat];exact cost)
  have same : Stage.around i 0 i := ⟨le_rfl,le_rfl⟩
  have within : Stage.around i 108 i := same.weaken (by decide)
  have life : MemberRun j.A (point j e.y i) c z :=
    ⟨j.ground,before,fun t d => (results t ⟨begin₀.trans d.1,d.2⟩).1.life i same,
      fun t d => clear i within t ⟨begin₀.trans d.1,d.2⟩⟩
  have bound := j.body_drift life (n:=18) (by rw [Nat.cast_ofNat];exact short)
    (fun t d => (results t ⟨begin₀.trans d.1,d.2⟩).2 i same)
  change (stateRow j.r j.h e.y z i).age.val ≤ (stateRow j.r j.h e.y c i).age.val + 2*18+2 at bound
  have on := Nat.lt_of_succ_lt (Stage.around.inner mid within).2
  obtain ⟨row,first⟩ := low c ⟨begin₀,le_rfl⟩
  have a := pitch_distance (s:=j.s) (n:=400) row.2.1 centre i on (by omega) right
  have b := pitch_distance (s:=j.s) (n:=400) l.full.2.1 on (j.s.Q/2) centre right (by omega)
  have last := l.late
  change 4*j.s.U ≤ 4*(stateRow j.r j.h e.y z (j.s.Q/2)).age.val + 3*j.s.Q at last
  unfold belowAt at first
  omega

end

/-! DuetSwept · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Duet -/
section
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}
open Legal Live.Parity
variable {s : Six.Schedule e} {d f : ℕ}
variable {scar : Fin 2 → ℕ}
open Seventeen.Locus Gap15 Cradle.Splice
/-- A predecessor whose last high row was recorded must have reached
the decision age no later than the protected cutoff. -/
theorem Linked.swept {w z : Time} (l : Linked e w z)
    (s : Six.Schedule e) (start : 3*j.s.high ≤ w)
    (dry : j.clearBand e.y (leadIn j.s w) (e.u-18*j.s.high)) :
    ∃ (p : j.Bare) (b : Time), p.y = e.y ∧ b ≤ z ∧
      b+18*j.s.high ≤ e.u ∧ p.atDecision w b := by
  have room := room_of_width j.s (Assembly.receiver.room g)
  have funds := Gap15.affordable room
  have seed := seed_date start
  have far : w < e.u-18*j.s.high := by
    by_contra! small
    apply l.highBefore s start dry le_rfl l.step.le
      (l.next.le.trans (tsub_le_iff_right.mp small))
    intro t d
    obtain ⟨row,low⟩ := l.prev.2.1 t d.2 (seed.ge.trans (add_le_add_left d.1 _))
    refine ⟨row,?_⟩
    change 4*(stateRow j.r j.h e.y t (j.s.Q/2)).age.val ≤ 3*j.s.Q at low
    have := (Ballot.margin j.s room).1
    have := (stages j.s).2.2.2
    unfold belowAt
    omega
  let c := min z (e.u-18*j.s.high)
  have wc : w ≤ c := le_min l.step.le far.le
  have before : c ≤ z := min_le_left _ _
  have ends : c ≤ e.u-18*j.s.high := min_le_right _ _
  have cost : 18*j.s.high ≤ e.u := le_of_not_gt fun bad => by
    rw [tsub_eq_zero_of_le bad.le] at far
    exact not_lt_of_ge zero_le far
  have budget : c+18*j.s.high ≤ e.u :=
    (add_le_add_left ends _).trans_eq (tsub_add_cancel_of_le cost)
  let p : j.Bare := ⟨e.y⟩
  have eq : p.y = e.y := rfl
  have prev : captures j.r j.h p.y w := by rw [eq];exact l.prev
  have over : j.clearBand p.y (leadIn j.s w) c := by
    rw [eq]
    exact fun x near t lo hi => dry x near t lo (hi.trans (add_le_add_left ends _))
  rcases p.sweep funds (Assembly.receiver.room g) prev start wc over with run|⟨b,bc,go⟩
  · have strip := p.body funds run.2
    by_cases atEnd : j.belowAt p.y (j.s.Q/2) c
    · have short : z ≤ c+18*j.s.high := by
        unfold c
        rcases le_total z (e.u-18*j.s.high) with a|a
        · rw [min_eq_left a];exact le_self_add
        rw [min_eq_right a,tsub_add_cancel_of_le cost]
        exact l.next.le
      apply False.elim
      apply l.highBefore s start dry wc before short
      intro t d
      rw [← eq]
      refine ⟨strip.rows t d,?_⟩
      rcases d.2.eq_or_lt with h|h
      · exact h.symm ▸ atEnd
      exact strip.low t ⟨d.1,h⟩
    have entry := p.from_capture room prev start wc
    have long := strip.reached run.2.2.1 (entry.2.2.2.2 _ ⟨le_self_add,le_rfl⟩) atEnd
    exact ⟨p,c,eq,before,budget,run,long,atEnd⟩
  exact ⟨p,b,eq,bc.trans before,(add_le_add_left bc _).trans budget,go⟩

end

/-! DuetPriorGoal · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Duet -/
section
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}
open Legal Live.Parity
variable {s : Six.Schedule e} {d f : ℕ}
variable {scar : Fin 2 → ℕ}
open Seventeen.Locus Gap15 Cradle.Splice
/-- A structural predecessor is enough, even if decoding rejected the
upper word or its kind was vacant. -/
def Prior (e : j.RecoveryWindow) : Prop :=
  ∃ (n : ℕ) (k w : Time), (n:Time)+1 = e.u ∧
    Nineteen.last j.r j.h e.y k n ∧ currentWord j.r j.h e.y w k

/-- A prior terminal cut, stopped before any late loss of local guards. -/
structure Cut (e : j.RecoveryWindow) (w z b : Time) : Prop where
  link : Linked e w z
  cost : 3*j.s.high ≤ w
  dry : j.clearBand e.y (leadIn j.s w) (e.u-18*j.s.high)
  stop : b+18*j.s.high ≤ e.u
  active : ∃ p : j.Bare, p.y = e.y ∧ p.atDecision w b

def Stays : Prop :=
  ∀ {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} (e : j.RecoveryWindow)
    {w z b}, Cut e w z b → captures j.r j.h e.y e.u → j.undoomed e.y b

def Written : Prop :=
  ∀ {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} (e : j.RecoveryWindow)
    {w z b}, Cut e w z b → j.undoomed e.y b → ∀ scar, LateBank e b scar

def Transfer : Prop :=
  ∀ {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} (e : j.RecoveryWindow)
    {w z b}, Cut e w z b → captures j.r j.h e.y e.u → j.undoomed e.y b → ∀ s : Six.Schedule e,
    ∃ scar, Shield e s scar ∧ Carried e b scar

end

/-! DuetFindCut · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Duet -/
section
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}
open Legal Live.Parity
variable {s : Six.Schedule e} {d f : ℕ}
variable {scar : Fin 2 → ℕ}
open Seventeen.Locus Gap15 Cradle.Splice
/-- Retain the structural commitment irrespective of the last decoded kind. -/
theorem linkedPrior (cap : captures j.r j.h e.y e.u) (uv : e.u ≤ e.v) (previous : Prior e) :
    ∃ w z, Linked e w z := by
  obtain ⟨n,k,w,eq,last,pick⟩ := previous
  have first := cap
  have endAt : (n:Time) < e.u := lt_of_lt_of_eq (lt_add_one _) eq
  have before := pick.1.2.1.trans (last.1.trans endAt.le)
  have chain : linkedDates j.r j.h e.y w e.u := by
    intro b h
    rcases le_or_gt b (n:Time) with early|late
    · obtain ⟨z,a,q⟩ := pick.recent j.gridline last h.1 early
      exact ⟨z,q.1.2.1,a.1,a.2.1,a.2.2.1⟩
    rcases lt_or_eq_of_le h.2 with low|rfl₀
    · have due : e.u ≤ k+Nineteen.lookback j.s := by
        obtain ⟨i,rfl⟩ := grid_candidate j.r j.h e.y j.gridline last.2.2.1
        have step := last.2.1
        rw [←Nat.cast_add] at step
        rw [←eq,←Nat.cast_succ,←Nat.cast_add]
        exact Nat.cast_le.mpr (Nat.succ_le_of_lt (Nat.cast_lt.mp step))
      exact ⟨k,pick.1.2.1,last.1.trans late.le,low.trans_le due,last.2.2.1⟩
    rw [rfl₀]
    have pos : 0 < (Nineteen.lookback j.s:Time) := by
      have q : 0 < j.s.Q := by have := (stages j.s).1;omega
      have h := (scales_pos j.s.plan.large j.s.n).2.2
      unfold Nineteen.lookback
      positivity
    exact ⟨e.u,before,le_rfl,lt_add_of_pos_right _ pos,first.1⟩
  obtain ⟨z,l,r,_,_,row,high⟩ := another_capture j.gridline pick.1.1 first
    (pick.1.2.1.trans_lt (last.1.trans_lt endAt)) chain
  refine ⟨w,z,cap,uv,pick.1.1,l,r,high,row,chain,?_,?_⟩
  · intro v after order capture
    obtain ⟨i,day⟩ := grid_candidate j.r j.h e.y j.gridline capture.1
    have vn : v ≤ n := by
      rw [day,←eq,←Nat.cast_succ,Nat.cast_lt] at order
      rw [day,Nat.cast_le]
      exact Nat.le_of_lt_succ order
    have vk : v ≤ k := le_of_not_gt fun later => last.2.2.2 _ later vn capture.1
    exact after.ne ((pick.earlier after.le vk).unique capture.self)
  rw [←eq]
  apply add_lt_add_left
  exact last.2.1.trans_le (add_le_add_left pick.1.2.2.1 _)

/-- The previous complete run with its actual entry, crossing, and duration. -/
theorem Cut.stretch {w z b : Time} (c : Cut e w z b) :
    Stretch j e.y (seedAt j.s w) b (j.s.Q/2) := by
  obtain ⟨p,eq,go⟩ := c.active
  have room := room_of_width j.s (Assembly.receiver.room g)
  have opening := (c.link.prev.2.1 _ (le_self_add.trans (seed_date c.cost).le)
    (seed_date c.cost).ge).2.opening
  rw [← eq] at opening ⊢
  exact ⟨(p.body (Gap15.affordable room) go.1.2).localize,
    room,opening,go.1.2.2.1,go.2.2⟩

end

/-! DuetWritten · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Duet -/
section
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}
open Legal Live.Parity
variable {s : Six.Schedule e} {d f : ℕ}
variable {scar : Fin 2 → ℕ}
open Seventeen.Locus Gap15 Cradle.Splice
/-- A continuing row has one physical codeword even if this is
the first write following a blank message. This proof does not
require the previous task's input words to have been correct. -/
theorem written : Written := by
  intro g j e w z b c hold scar
  let A := Ribbon.receiver305 g
  let x := atMachine A j e.y (seedAt j.s w) b
  have ridge := c.stretch
  have data : Two j e.y (seedAt j.s w) b x := actualFeeds A j ridge
  have kept : (issued A j x).kind ≠ .vac := by
    intro dead
    have on : 0 < j.s.Q := by have := (stages j.s).1; omega
    have die := (WorkBand.retire A j ridge data on).trans (decide_eq_true (Or.inr dead))
    exact Bool.false_ne_true ((hold 0 on).symm.trans die)
  by_cases empty : x.center.2.1.kind = .vac
  · have on : 0 < j.s.Q := by have := (stages j.s).1; omega
    have die := (WorkBand.retire A j ridge data on).trans (decide_eq_true (Or.inl empty))
    exact (Bool.false_ne_true ((hold 0 on).symm.trans die)).elim
  have clean : j.proper x := WorkBand.Cycle.machineClean A j
  have live : (j.U.Tr x).1.kind ≠ .vac := fun bad =>
    kept (by rw [WorkBand.Finish.issuedExact A j clean];exact bad)
  exact ⟨_,fun f _ k => WorkBand.Banks.holdWord A j ridge data clean empty live f k⟩

end

/-! DuetSealGoal · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Duet -/
section
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}
open Legal Live.Parity
variable {s : Six.Schedule e} {d f : ℕ}
variable {scar : Fin 2 → ℕ}
open Seventeen.Locus Gap15 Cradle.Splice
open Stage.Doom
/-- A stopped retirement, viewed inside one undamaged cone. We need no
prediction about positions that will lose their guard near the end. -/
structure Tail (e : j.RecoveryWindow) (a c : Time) (i : ℕ) : Prop where
  bound : a ≤ c
  endAt : c ≤ e.u
  budget : byTime j.s a e.u (36*j.s.Q)
  bundle : ∀ k, Stage.around i 108 k →
    Seventeen.Locus.Column j.A (Nineteen.place j.s e.y k) a e.u
  row : members j.r j.h e.y a
  cold : coldRow j e.y a
  sealed : ∀ t ∈ Set.Icc a c, ∀ k, Stage.around i 108 k →
    belonging j.A e.y (Nineteen.place j.s e.y k) t →
    shut (stateRow j.r j.h e.y t k)
  inside : Stage.inside j.s i 108

def SealedCone : Prop :=
  ∀ {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} (e : j.RecoveryWindow)
    {a c : Time} {i n k : ℕ}, Tail e a c i → Stage.around i (108-n) k →
    n ≤ 108 → ∀ t ∈ Set.Icc a e.u, byTime j.s c t n →
    belonging j.A e.y (Nineteen.place j.s e.y k) t →
    shut (stateRow j.r j.h e.y t k)

end

/-! DuetSealedCone · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Duet -/
section
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}
open Legal Live.Parity
variable {s : Six.Schedule e} {d f : ℕ}
variable {scar : Fin 2 → ℕ}
open Seventeen.Locus Gap15 Cradle.Splice
open Stage.Doom
/-- A terminal pitch cannot be replaced by a young pitch through
a narrow end interval. Each candidate donor and each surviving
call must draw on the previous, one-pitch wider, slice. -/
theorem sealedCone : SealedCone := by
  intro g j e a c i n k tail atK bound t date cost ownK
  have funds := affordable (room_of_width j.s (Assembly.receiver.room g))
  have slack : stopAt j.s + 36*j.s.Q < j.s.U-1 := by
    have l := funds.fit.2.2
    have := (stages j.s).1
    unfold shrinkAges at l
    omega
  induction n generalizing k t with
  | zero =>
    simp only [byTime,Nat.cast_zero,zero_mul,add_zero] at cost
    exact tail.sealed _ ⟨date.1,cost⟩ k atK ownK
  | succ n ih =>
    have wide : Stage.around i 108 k := atK.weaken (by omega)
    have on := Stage.around.inner tail.inside wide
    have ok := Nat.lt_of_succ_lt on.2
    have start := own tail.row ok
    apply inherited funds ((tail.bundle k wide).short date.2) ownK date.1
      (date.2.trans tail.budget) slack start
      (tail.sealed _ ⟨le_rfl,tail.bound⟩ k wide start) tail.cold
    intro v low used y near h
    have earlier : byTime j.s c v n := cost.spend used
    have d : v ∈ Set.Icc a e.u := ⟨low, le_self_add.trans (used.trans date.2)⟩
    rcases near with rfl|⟨side,rfl⟩
    · exact ih (atK.weaken (by omega)) (by omega) v d earlier h
    cases side
    · cases k with
      | zero => omega
      | succ m =>
        rw [(j.pitch_next e.y m).2] at h ⊢
        exact ih (k:=m) (by unfold Stage.around at atK ⊢;omega) (by omega) v d earlier h
    · rw [(j.pitch_next e.y k).1] at h ⊢
      exact ih (k:=k+1) (by unfold Stage.around at atK ⊢;omega) (by omega) v d earlier h

end

/-! DuetRetireSide · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Duet -/
section
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}
open Legal Live.Parity
variable {s : Six.Schedule e} {d f : ℕ}
variable {scar : Fin 2 → ℕ}
open Seventeen.Locus Gap15 Cradle.Splice
open Stage.Doom
variable {a b c w z : Time}
/-- A whole protected cone strictly to one side of the middle pitch. -/
theorem spare (e : j.RecoveryWindow) (uv : e.u ≤ e.v) :
    ∃ i : ℕ, j.s.Q/2 + 200 ≤ i ∧ i ≤ j.s.Q/2 + 600 ∧ Stage.inside j.s i 110 ∧
      ∀ k, Stage.around i 110 k → Fourteen.guard j.M j.h (Nineteen.place j.s e.y k) e.u true := by
  have huge := Stage.patch_size (s:=j.s) (room_of_width j.s (Assembly.receiver.room g))
  obtain ⟨z,all⟩ := Curtain.cover e
  let i := if z ≤ j.s.Q/2+310 then j.s.Q/2+600 else j.s.Q/2+200
  have mid : Stage.inside j.s i 110 := by unfold Stage.inside i;split <;> omega
  refine ⟨i,by unfold i;split <;> omega,by unfold i;split <;> omega,mid,?_⟩
  intro k near
  by_contra bad
  obtain ⟨l,h⟩ := all k ⟨(Stage.around.inner mid near).2.trans' (Nat.lt_succ_self k),
    e.u,⟨le_rfl,uv⟩,bad⟩
  unfold Stage.around i at near
  split at near <;> omega

theorem Cut.ceiling (h : Cut e w z b) :
    e.u-18*j.s.high+18*j.s.high = e.u :=
  tsub_add_cancel_of_le (le_add_self.trans h.stop)

theorem Cut.enough (h : Cut e w z b) : b ≤ e.u-18*j.s.high :=
  le_tsub_of_add_le_right h.stop

theorem Cut.paid (h : Cut e w z b) : seedAt j.s w+2817*j.s.high < b := by
  obtain ⟨_,_,act⟩ := h.active
  exact Doom.lateEnough (j:=j) act.2.1

theorem Cut.budget (h : Cut e w z b) (last : e.u-18*j.s.high ≤ Doom.expiry j.s a) :
    byTime j.s a e.u (36*j.s.Q) := by
  have charge := last.trans (Doom.priced j.s a)
  have rate : 18*j.s.high ≤ 108*(j.s.low/4) := by
    have d := (limits j.s).2.2.2.2
    rify at d ⊢;linarith
  rw [←h.ceiling]
  apply (add_le_add charge rate).trans
  rw [add_assoc,←add_mul]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ zero_le
  exact_mod_cast (show 24*j.s.Q + 108 ≤ 36*j.s.Q by have := (stages j.s).1;omega)

end

/-! DuetCutRest · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Duet -/
section
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}
open Legal Live.Parity
variable {s : Six.Schedule e} {d f : ℕ}
variable {scar : Fin 2 → ℕ}
open Seventeen.Locus Gap15 Cradle.Splice
open Stage.Doom
variable {a b c w z : Time}
/-- Extend the watch on just the adjacent columns of a protected pitch.
The whole rim is never assumed to remain protected through capture. -/
theorem Cut.localColumn (h : Cut e w z b) (ba : b ≤ a) {n : ℕ}
    (mid : Stage.inside j.s i 110)
    (free : ∀ k, Stage.around i 110 k →
      Fourteen.guard j.M j.h (Nineteen.place j.s e.y k) e.u true)
    (near : Stage.around i 108 n) :
    Seventeen.Locus.Column j.A (Nineteen.place j.s e.y n) a e.u := by
  have paid : seedAt j.s w+2*j.s.high < a :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 2817)
      zero_le)).trans_lt (h.paid.trans_le ba)
  have warm : seedAt j.s w+j.s.high < a :=
    lt_of_le_of_lt (add_le_add le_rfl (by rw [two_mul];exact le_self_add)) paid
  have ready : j.s.high ≤ a := le_add_self.trans warm.le
  have field (k) (around : Stage.around i 110 k) (v : Time) (deep : seedAt j.s w ≤ v)
      (last : v ≤ e.u) : Fourteen.guard j.M j.h (Nineteen.place j.s e.y k) v true :=
    shieldBack e h.link.cap h.dry (Nat.lt_of_succ_lt (Stage.around.inner mid around).2)
      (free k around) deep last
  refine ⟨j.ground,rfl,rfl,rfl,ready,?_,?_⟩
  · intro v d _
    have test := field n (near.weaken (by decide)) v
      (le_self_add.trans (warm.le.trans d.1.le)) d.2
    exact ⟨⟨fun _ l => False.elim ((ready.trans_lt d.1).not_ge l),fun _ => test⟩,test⟩
  intro side v date u vu fee
  have deep : seedAt j.s w+j.s.high < u := by
    change v < u+j.s.high at fee
    rw [two_mul,←add_assoc] at paid
    exact lt_of_add_lt_add_right ((paid.trans_le date.1).trans fee)
  have ax : Fourteen.guard j.M j.h (Gap15.near j.A (Nineteen.place j.s e.y n) side) u true := by
    have hi := Stage.around.inner mid (near.weaken (by decide))
    cases side
    · cases n with
      | zero => omega
      | succ m =>
        rw [(j.pitch_next e.y m).2]
        exact field _ (by unfold Stage.around at near ⊢;omega) u
          (le_self_add.trans deep.le) (vu.trans date.2)
    rw [(j.pitch_next e.y n).1]
    exact field _ (by unfold Stage.around at near ⊢;omega) u
      (le_self_add.trans deep.le) (vu.trans date.2)
  exact ⟨⟨fun _ l => False.elim ((le_add_self.trans_lt deep).not_ge l),fun _ => ax⟩,ax⟩

theorem Cut.ofRest (h : Cut e w z b)
    (r : Resting j e.y b (e.u-18*j.s.high) a) :
    ∃ i, j.s.Q/2+200 ≤ i ∧ i ≤ j.s.Q/2+600 ∧ Tail e a (e.u-18*j.s.high) i := by
  obtain ⟨i,left,right,mid,free⟩ := spare e h.link.order
  refine ⟨i,left,right,r.time.2,tsub_le_self,h.budget r.short,
    fun _ near => h.localColumn r.time.1 mid free near,r.row,r.cold,?_,?_⟩
  · intro t date k near child
    exact r.shutAt t date k (by unfold Stage.around at near;unfold Twelve.center;omega) child
  unfold Stage.inside at *
  omega

end

/-! DuetStays · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Duet -/
section
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}
open Legal Live.Parity
variable {s : Six.Schedule e} {d f : ℕ}
variable {scar : Fin 2 → ℕ}
open Seventeen.Locus Gap15 Cradle.Splice
open Stage.Doom
variable {a b c w z : Time}
theorem Cut.rest (h : Cut e w z b) (exit : agreed j e.y b) :
    ∃ a, Resting j e.y b (e.u-18*j.s.high) a := by
  have sectionDry : j.clearBand e.y (seedAt j.s w) (e.u-18*j.s.high) :=
    fun x near t l r => h.dry x near t (le_self_add.trans_lt l) r
  refine resting (j:=j) (Assembly.receiver.room g) h.stretch.strip h.paid
    h.stretch.late (j.outer_rim sectionDry) ?_ h.enough exit
  intro t date
  have step : w ≤ b := by
    obtain ⟨_,_,go⟩ := h.active
    exact go.1.1
  obtain ⟨v,_,first,age,cap⟩ :=
    h.link.linked t ⟨step.trans date.1,date.2.trans tsub_le_self⟩
  exact ⟨v,first,age,cap⟩

/-- The actual old decision cannot have retired the colony. An intact
pitch outside the struck cone would still be too old at capture. -/
theorem stays : Stays := by
  intro g j e w z b h cap
  have band := h.stretch
  have agree := trueRetirement (Ribbon.receiver305 g) j band
  intro n on
  by_contra! die
  have doomed : agreed j e.y b := by
    by_contra bad
    exact agree (Doom.divide ⟨n,on,Bool.eq_true_of_not_eq_false die⟩ bad)
  obtain ⟨a,r⟩ := h.rest doomed
  obtain ⟨i,left,right,tail⟩ := h.ofRest r
  have ok := Stage.around.inner tail.inside (k:=i) (by unfold Stage.around;omega)
  have ownI := Nat.lt_of_succ_lt ok.2
  obtain ⟨members,young⟩ := cap.2.1 e.u le_rfl le_self_add
  have fee : byTime j.s (e.u-18*j.s.high) e.u 108 := by
    apply h.ceiling.ge.trans
    apply add_le_add le_rfl
    rw [Nat.cast_ofNat]
    have d := (limits j.s).2.2.2.2
    rify at d ⊢;linarith
  have age := (sealedCone e tail (by unfold Stage.around;omega)
    le_rfl e.u ⟨tail.bound.trans tail.endAt,le_rfl⟩ fee (own members ownI)).1
  change j.s.U-2*j.s.Q < (stateRow j.r j.h e.y e.u i).age.val at age
  change 4*(stateRow j.r j.h e.y e.u (j.s.Q/2)).age.val ≤ 3*j.s.Q at young
  have large := Stage.patch_size (s:=j.s) (room_of_width j.s (Assembly.receiver.room g))
  have room : 4*j.s.Q ≤ j.s.U := le_add_self
  have pitch := pitch_distance (s:=j.s) (n:=600) members.2.1
    (show j.s.Q/2 < j.s.Q by omega) i ownI (by omega) right
  omega

end

/-! DuetClipped · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Duet -/
section
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}
open Legal Live.Parity
variable {s : Six.Schedule e} {d f : ℕ}
variable {scar : Fin 2 → ℕ}
open Seventeen.Locus Gap15 Cradle.Splice
open Stage.Doom
variable {a b c w z : Time}
/-- Any longer protected prefix forces a further actual capture
strictly between the two that were linked. -/
theorem Cut.clipped (h : Cut e w z b) (hold : j.undoomed e.y b) :
    Caller.Clip j e.y (seedAt j.s w) b (e.u-18*j.s.high) (j.s.Q/2) ∧
      e.u-18*j.s.high ≤ splitEnd j.s b := by
  obtain ⟨p,eq,go⟩ := h.active
  have room := Assembly.receiver.room g
  have small := room_of_width j.s room
  have body := p.body (Gap15.affordable small) go.1.2
  have dry := h.dry
  have cap := h.link.prev
  have gap := h.link.gap
  have bt := h.enough
  rw [← eq] at dry cap gap hold ⊢
  have first := (p.from_capture small cap h.cost (go.1.1.trans bt)).2.2.2.1
  have safe := j.pitch_dry dry (show leadIn j.s w + j.s.high ≤ seedAt j.s w from le_rfl)
    ((le_self_add.trans go.1.2.2.1).trans bt) first
  have dry' : j.clearBand p.y (seedAt j.s w) (e.u-18*j.s.high) :=
    fun y q t l r => dry y q t (le_self_add.trans_lt l) r
  suffices span : e.u-18*j.s.high ≤ splitEnd j.s b from
    ⟨⟨room,body.localize,go.2.1,go.2.2,hold,bt,.inl span,j.outer_rim dry',safe⟩,span⟩
  by_contra! short
  have band : j.clearBand p.y (seedAt j.s w) (splitEnd j.s b) :=
    fun y q t l r => dry' y q t l (r.trans (add_le_add_left short.le _))
  obtain ⟨l,t,near,lt,bound,_,_,fresh⟩ := body.physical_capture room go.2.1 band go.2.2 hold
  have after : w < l := lt_of_add_lt_add_right ((go.delay h.cost).trans_lt near)
  exact gap t (after.trans lt) ((bound.trans_lt short).trans_le tsub_le_self) fresh

end

/-! DuetTransfer · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Duet -/
section
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}
open Legal Live.Parity
variable {s : Six.Schedule e} {d f : ℕ}
variable {scar : Fin 2 → ℕ}
open Seventeen.Locus Gap15 Cradle.Splice
open Stage.Doom
variable {a b c w z : Time}
/-- The same set of exempt symbols suffices for all of the physical
rechecks and for the last writes of the previous encoder. -/
theorem commonSpace (e : j.RecoveryWindow) (s : Six.Schedule e)
    (cap : captures j.r j.h e.y e.u) :
    ∃ scar, Shield e s scar ∧
    ∀ f : Scalar.Symbols j.s, Twenty.outside scar f.val →
      ∀ k : Scalar.Bits j.s (Ribbon.receiver305 g).degree,
        let i := Caller.offset j.s f k
        Stage.inside j.s i (Twelve.reach+108) ∧
          ∀ n, Stage.around i (Twelve.reach+108) n →
            Fourteen.guard j.M j.h (Nineteen.place j.s e.y n) e.u true := by
  let A := Ribbon.receiver305 g
  let job := e
  obtain ⟨scar,edge,covers⟩ :=
    Curtain.spaceWithEdge job A.scale A.margins.smallGap A.width s.above.core.size
  refine ⟨scar,⟨edge,?_⟩,?_⟩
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

theorem transfer : Transfer := by
  intro g j e w z b h cap hold s
  obtain ⟨scar,shield,quiet⟩ := commonSpace e s cap
  obtain ⟨clip,span⟩ := h.clipped hold
  have fee : byTime j.s (e.u-18*j.s.high) e.u 108 := by
    apply h.ceiling.ge.trans
    apply add_le_add le_rfl
    rw [Nat.cast_ofNat]
    have d := (limits j.s).2.2.2.2
    rify at d ⊢;linarith
  refine ⟨scar,shield,?_⟩
  intro f away k
  let A := Ribbon.receiver305 g
  have on : Caller.offset j.s f k < j.s.Q := Scalar.inside (s:=j.s) A.scale f k
  obtain ⟨mid,guard⟩ := quiet f away k
  refine ⟨Caller.protectedEnd A j clip on span tsub_le_self fee mid ?_,
    Caller.spent A j clip on⟩
  intro n near v time
  exact shieldBack e h.link.cap h.dry (Nat.lt_of_succ_lt (Stage.around.inner mid near).2)
    (guard _ near) time.1 time.2

end

section
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
open Legal Live.Parity
open Seventeen.Locus Gap15 Cradle.Splice
open Stage.Doom
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {t w z : Time} {y : ℤ}

/-- The strike soon after the first capture leaves the previous decoder's whole reach dry. -/
theorem Linked.dry (link : Linked e w z) (h : Struck e y t) (init : j.startBirth) :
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
  have dist : |y-x| < 4*(j.s.next.B:ℤ) := by
    have place := Ten.in_I.mp h.hit.1
    simp only [Bool.false_eq_true,ite_false] at place
    unfold Stage.reach at near
    rw [abs_lt]
    omega
  have room := Nineteen.anchor_room j.s (room_of_width _ (Assembly.receiver.room g))
  have nearTime : t < q + 5*j.s.next.high := by
    have lead : w ≤ leadIn j.s w + 3*j.s.high := le_tsub_add
    have one : 1 ≤ j.s.high := by
      unfold Level.high
      exact_mod_cast (show 1 ≤ Eleven.upper j.s.plan.R j.s.n from (scales_pos j.s.plan.large j.s.n).2.2)
    have small := link.lag
    rify at lead reach small up one room ⊢
    linarith only [lead,reach,small,up,one,room]
  have order : q < t+5*j.s.next.high :=
    ((le_self_add.trans endAt).trans_lt later).trans_le le_self_add
  have close := (abs_lt.mp (h.near (dist.trans_le (by unfold Ten.grip;omega)) nearTime order bad).2).2
  rify at endAt later
  linarith only [endAt,later,close]

theorem findCut (init : j.startBirth) (h : Struck e y t) (s : Six.Schedule e)
    (cap : captures j.r j.h e.y e.u) (previous : Prior e) :
    ∃ w z b, Cut e w z b := by
  obtain ⟨w,z,prior⟩ := linkedPrior cap (s.above.date.1.trans s.above.date.2) previous
  have clean := prior.dry h init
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

/-- With any earlier commitment, one mask covers the strike and leaves one full codeword at the
first capture, whether or not the window ends in a switch. -/
theorem existing (init : j.startBirth) (h : Struck e y t) (s : Six.Schedule e)
    (cap : captures j.r j.h e.y e.u) (previous : Prior e) :
    ∃ scar, Shield e s scar ∧ conforms (s:=j.s) (Ribbon.receiver305 g).scale scar (oldAt e) := by
  obtain ⟨w,z,b,c⟩ := findCut init h s cap previous
  have alive := stays e c cap
  obtain ⟨scar,shield,trace⟩ := transfer e c cap alive s
  exact ⟨scar,shield,lateWriter e cap (written e c alive scar) trace⟩

end

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any
