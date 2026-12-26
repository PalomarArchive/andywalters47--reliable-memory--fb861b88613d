module

public import Gacs.Paper.Frontier.Proper
public import Lantern23.TagCheck
public import Vote.Terminal
public import Estuary23.BallotTape

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Soundings.Cove
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Access Live.Desk Live.Parity Template
open scoped Classical Control Template.Eval
open Stage Gap15 Seventeen.Locus Stage.Pending WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter
open WorkBand.Cycle.Shelter.Duet
noncomputable section
set_option maxRecDepth 4600
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.RecoveryWindow}
  {r k : Fin 3} {i : ℕ} {u v t : Time} {s : Six.Schedule e} {p : Duet.Any.Record e r}

open WorkBand.Ballots

theorem quiet {P : Tower} {n m : ℕ} {π : Plan} {v : Literal π m}
    {a : Ten.Input (P.floor n).S} {z : (P.floor n).S}
    (same : P.program.rules = (machine v).rules Template.calls)
    (step : Ten.produced (P.floor n).L (P.floor n).Tr a z)
    (occupied : (P.cell n z).2.kind.live)
    (off : ¬ (command P n a.center).capture r.val = true) (l : Eval.Lane) :
    held P n z r l = held P n a.center r l := by
  cases n with
  | zero =>
    let b := neighborhood P.low (Caller.triple P a)
    let d := (Physical.switch P.jobs b).effect.mail
    let x := Caller.Field.portsAt P 0 a
    let c := (Physical.config P.low P.jobs).upperUtility
    have write : (Caller.bank P 0 z).votes.localBits =
        (Live.collect P.low c (Live.ports x View.out)).localBits := by
      rw [Caller.baseMemory step]
      have h := congrArg Votes.localBits (Store.read_fields P.low d.votes.localBits d).1
      exact h
    have age : Live.clock P.low x.center.out.age = command P 0 a.center := by
      erw [WorkBand.command,Tower.cell,Caller.oldTag step];rfl
    have old : x.center.out.old = (Caller.bank P 0 a.center).votes := by
      erw [Caller.bank,Caller.oldTag step];rfl
    unfold Ballots.held
    rw [write]
    simp only [Live.collect,Live.ports,age,off,Bool.false_eq_true,ite_false,old]
  | succ n =>
    rw [upperPanel same step occupied,Eval.keep,ite_eq_right (mt (Ballots.captures a r).mpr off)]
    rfl
#print axioms quiet

def clear (e : j.RecoveryWindow) (i : ℕ) : Prop :=
  Stage.inside j.s i Curtain.radius ∧ j.cleanStrip e.y i Curtain.radius e.u e.v

theorem prepared (hp : Duet.Any.fitsSix e s r p) (yes : clear e i) :
    Curtain.carries e i p.a s.summit ∧ j.pinTime p.a Twelve.reach ≤ p.b ∧
    p.b < s.summit ∧ endAge j.s r ≤ heightAt j e.y i p.b := by
  have on := lt_of_le_of_lt (Nat.le_add_right i _) (Nat.lt_of_succ_lt yes.1.2)
  have la := p.run.launch i on
  have warm := p.run.passage.heated on (le_self_add.trans la.warm.le)
    la.ends ((Nat.le_succ _).trans la.post.ge)
  have hot : p.a+2820*j.s.high ≤ p.b := warm.le.trans la.ends
  have paid : p.a+2*j.s.high ≤ p.b :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 2820) zero_le) _).trans hot
  have pin : j.pinTime p.a Twelve.reach ≤ p.b := by
    rw [j.pin_cost]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right
      (by norm_num : (2814:Time) ≤ 2820) zero_le) _).trans hot
  have bt : p.b < s.summit := by rw [hp.2.2.1];exact (s.compute r).right.hi
  have safe : ¬risk e p.a p.b := by rw [hp.2.1,hp.2.2.1];exact hp.2.2.2
  have rooms := p.run.passage.room
  have band := fun v d => Curtain.stand s.above rooms yes.1 yes.2 p.within.1 paid safe
    (v:=v) d
  have last := p.within.2.1.le.trans bt.le
  obtain ⟨life,free⟩ := Stage.patch_ready (yes.1.smaller (by decide))
    (yes.2.sub (by decide) p.within.1 s.above.date.2) last (fun v d => (band v d).1)
  refine ⟨⟨life,fun v d => (band v ⟨d.1,d.2.le⟩).2 d.2,free⟩,pin,bt,?_⟩
  have pivot : p.i < j.s.Q := Nat.lt_of_succ_lt p.core.inner.2
  have bound : heightAt j e.y p.i p.b ≤ heightAt j e.y i p.b + j.s.Q :=
    pitch_distance (s:=j.s) (n:=j.s.Q)
      (p.run.passage.strip.rows p.b ⟨p.within.2.1.le,le_rfl⟩).2.1 on _ pivot (by omega) (by omega)
  rw [p.late] at bound
  unfold endRound at bound
  unfold endAge
  omega
#print axioms prepared

/-- On a protected column the actual decision bank of pass r remains readable,
even if another part of the row is lost. -/
theorem stored (hp : Duet.Any.fitsSix e s r p) (yes : clear e i)
    (after : p.b ≤ t) (last : t ≤ s.summit) (lane : Eval.Lane) :
    Ballots.bit j e.y i r lane t = Ballots.bit j e.y i r lane p.b := by
  obtain ⟨paid,hot,_,endAt⟩ := prepared hp yes
  have run := paid.1.during p.within.2.1.le after last
  let x := point j e.y i
  obtain ⟨l⟩ := PairGrid.build j.ground.regular.finite x x after
  let A := Ribbon.receiver305 g
  let read := fun z => Ballots.held A.frame j.n z r lane
  have each (n : ℕ) (bound : n ≤ l.n) :
      read (j.h x (l.date n)) = read (j.h x p.b) := by
    induction n with
    | zero => rw [l.first]
    | succ n ih =>
      have prev := Nat.le_of_succ_le bound
      refine Eq.trans ?_ (ih prev)
      by_cases same : j.h x (l.date (n+1)) = j.h x (l.date n)
      · exact congrArg read same
      obtain ⟨w,act,eq⟩ := PairGrid.active (A:=j.A) l run bound same
      have hold : j.h x w = j.h x (l.date n) := eq
      have left := (l.point prev).1
      have right := (l.point prev).2.1
      have cool := endAt.trans (Curtain.clock paid hot left (right.trans last))
      have live := run.active ⟨(l.point bound).1,(l.point bound).2.1⟩
      have past : ¬(Live.clock j.s (heightAt j e.y i (l.date n))).capture r.val = true :=
        fun h => cool.not_gt ((Ballots.active j.s r p.run.passage.room _).mp h).2
      have off : ¬(WorkBand.command A.frame j.n (j.h x w)).capture r.val = true := by
        rw [hold]
        exact past
      rw [← hold]
      exact quiet (n:=j.n) (WorkBand.sized A).rule act.called live off lane
  have done := each l.n le_rfl
  rw [l.last] at done
  exact done

#print axioms stored

end
end Gacs.Paper.Frontier.Cradle.Glass.Soundings.Cove
namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

namespace Ballots
variable {l : Eval.Lane}
variable {ctx : Prop} (f : Pass j o lo hi pivot r ctx) (eq : Equipped D.toTower v)
  (on : i < j.s.Q) (inRange : Eval.target j.s l < j.s.Q)

include f on inRange

theorem towardFromPass (inside : u ∈ Set.Icc lo hi) (ne : i ≠ Eval.target j.s l) :
    (portsAt j o i u).side (heading D.toTower j.n (j.h (point j o i) u) l) =
      j.h (point j o (nextPitch i (Eval.target j.s l))) u := by
  have side : position D.toTower j.n (j.h (point j o i) u) = i := (f.passage.identified on inside).2
  have loc : Gap15.near j.A (point j o i)
      (heading D.toTower j.n (j.h (point j o i) u) l) =
      point j o (nextPitch i (Eval.target j.s l)) := by
    unfold heading
    rw [side]
    change Gap15.near j.A (point j o i) (decide ((i:ℤ) < (Eval.target j.s l:ℤ))) = _
    unfold nextPitch
    split
    · rw [decide_eq_true (by omega)]
      exact (j.pitch_next o _).1
    rw [decide_eq_false (by omega)]
    obtain _|i := i
    · omega
    exact (j.pitch_next o _).2
  exact (f.port on (closer ne on inRange).1 inside loc).1

theorem protectedAtFromPass (inside : u ∈ Set.Icc lo hi) :
    shield D.toTower j.n (portsAt j o i u) l := by
  intro diff
  have ne : i ≠ Eval.target j.s l := by
    intro eq
    apply diff
    exact (f.passage.identified on inside).2.trans (congrArg Nat.cast eq)
  have move := towardFromPass f on inRange inside ne
  have target : (D.cell j.n (j.h (point j o (nextPitch i (Eval.target j.s l))) u)).2.kind = .member :=
    ((f.passage.strip.rows u inside).2.2 _ (closer ne on inRange).1).2
  rw [←move] at target
  exact target

include eq

theorem transitionFromPass (inside : u ∈ Set.Icc lo hi) (out : t ∈ Set.Icc lo hi)
    (step : Gap15.producedAt j.A (point j o i) u t) :
    bit j o i r l t =
      if beginAge j.s r ≤ heightAt j o i u ∧ heightAt j o i u < endAge j.s r
      then input j o i r l u else bit j o i r l u := by
  have live : (D.cell j.n (j.h (point j o i) t)).2.kind.live := by
    have m : (D.cell j.n (j.h (point j o i) t)).2.kind = .member := (f.passage.identified on out).1
    rw [m];decide
  have update := actual (P:=D.toTower) (n:=j.n) (i:=portsAt j o i u)
    (z:=j.h (point j o i) t) eq.rule step live r l (protectedAtFromPass f on inRange inside)
  change bit j o i r l t = if (Live.clock j.s (heightAt j o i u)).capture r.val then
      input j o i r l u else bit j o i r l u at update
  simpa only [active j.s r f.passage.room] using update

end Ballots
end
end Gacs.Paper.Frontier.WorkBand

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

namespace Ballots
variable {l : Eval.Lane}
variable {ctx : Prop} (f : Pass j o lo hi pivot r ctx) (eq : Equipped D.toTower v)
  (on : i < j.s.Q) (inRange : Eval.target j.s l < j.s.Q)
include f eq on inRange

theorem stoppedFromPass (range : w ∈ Set.Icc lo hi) (last : endAge j.s r ≤ heightAt j o i w) :
    ∃ u ∈ Set.Icc lo hi, heightAt j o i u + 1 = endAge j.s r ∧
      bit j o i r l w = input j o i r l u := by
  let x := point j o i
  let phase := endAge j.s r - 1
  have first := spanSize j.s r f.passage.room
  have early : heightAt j o i lo < phase := by
    have h := (interval j.s r f.passage.room).2.1
    have q := f.passage.small on
    unfold phase endAge;omega
  have whole := f.passage.run on
  have life : MemberRun j.A x lo w := ⟨j.ground,range.1,
    fun t e => whole.live _ ⟨e.1,e.2.trans range.2⟩,
    fun t e => whole.tests _ ⟨e.1,e.2.trans range.2⟩⟩
  have safe := fun t (h : t ∈ Set.Icc lo w) =>
    Ballot.notCut f.passage.strip on f.passage.time t ⟨h.1,h.2.trans range.2⟩
  have top : phase < heightAt j o i w := by unfold phase;omega
  obtain ⟨d,e,start,bound,step,day,_,value,_⟩ := Ballot.sourceAt life safe phase 0
    (fun z => held D.toTower j.n z r l) (input j o i r l)
    (by
      intro grid h n₀ changed
      obtain ⟨d,read,old⟩ := PairGrid.active (A:=j.A) grid life n₀ changed
      refine ⟨d,read,old,?_⟩
      intro lower
      change phase ≤ heightAt j o i d at lower
      have before := (grid.point n₀).2.1
      have late : lo ≤ d := by
        by_contra! e
        have same : j.h x lo = j.h x d := read.held _ e.le
          ((grid.point n₀.le).1.trans_lt (grid.strict _ _ (Nat.lt_succ_self _) n₀))
        apply early.not_ge
        change phase ≤ Ballot.ageAt j x lo
        unfold Ballot.ageAt
        rw [same]
        exact lower
      have dw := read.before.le.trans before
      have last := dw.trans range.2
      have p := transitionFromPass f eq on inRange ⟨late,last⟩
        ⟨(grid.point n₀).1,before.trans range.2⟩ read.called
      change bit j o i r l _ = if heightAt j o i d = phase then _ else bit j o i r l d
      have iff : (beginAge j.s r ≤ heightAt j o i d ∧ heightAt j o i d < endAge j.s r) ↔
          heightAt j o i d = phase := by unfold phase at lower ⊢;omega
      simpa only [iff] using p) early top
  change heightAt j o i d = phase at day
  exact ⟨d,⟨start.le,step.before.le.trans (bound.trans range.2)⟩,by unfold phase at day;omega,
    value.symm⟩

theorem sourceFromPass (date : t ∈ Set.Icc lo hi)
    (high : beginAge j.s r + 2*hops i (Eval.target j.s l) < heightAt j o i t) :
    ∃ u ∈ Set.Icc lo hi,
      beginAge j.s r + 2*hops i (Eval.target j.s l) ≤ heightAt j o i u ∧
      heightAt j o i u < endAge j.s r ∧ bit j o i r l t = input j o i r l u := by
  have spacing : resetAge j.s r ≤ beginAge j.s r := by unfold resetAge beginAge;omega
  have fresh := f.passage.small on
  have budget := spanSize j.s r f.passage.room
  rcases lt_or_ge (heightAt j o i t) (endAge j.s r) with young|late
  · obtain ⟨u,start,order,call,age⟩ := f.passage.previous on date.1 date.2 (by omega)
    have last := order.trans date.2
    have warm := f.passage.heated on start last (by omega)
    have bound : heightAt j o i u ≤ heightAt j o i t :=
      f.passage.strip.monotone on warm.le order date.2
    refine ⟨u,⟨start,last⟩,by omega,by omega,?_⟩
    rw [transitionFromPass f eq on inRange ⟨start,last⟩ date call,ite_eq_left (by omega)]
  obtain ⟨u,inside,age,bit⟩ := stoppedFromPass f eq on inRange date late
  exact ⟨u,inside,by unfold hops;omega,by omega,bit⟩

end Ballots
end
end Gacs.Paper.Frontier.WorkBand

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

namespace Ballots
variable {l : Eval.Lane}
variable {ctx : Prop} (f : Pass j o lo hi pivot r ctx) (eq : Equipped D.toTower v)
  (on : i < j.s.Q) (inRange : Eval.target j.s l < j.s.Q)
variable {value : Bool} (terminal : ∀ t ∈ Set.Icc lo hi,
    beginAge j.s r ≤ heightAt j o (Eval.target j.s l) t →
    heightAt j o (Eval.target j.s l) t < endAge j.s r →
    Caller.Field.terminal D.toTower j.n (j.h (point j o (Eval.target j.s l)) t) = value)
include f eq terminal
include inRange on

theorem broadcastFromPass
    (date : t ∈ Set.Icc lo hi)
    (high : beginAge j.s r + 2*hops i (Eval.target j.s l) < heightAt j o i t) :
    bit j o i r l t = value := by
  generalize dist : hops i (Eval.target j.s l) = d at high
  induction d using Nat.strong_induction_on generalizing i t with
  | ind d ih =>
    obtain ⟨u,inside,age,stop,load⟩ := sourceFromPass f eq on inRange date (dist.symm ▸ high)
    rw [load]
    unfold Ballots.input Ballots.copy
    have loc : position D.toTower j.n (portsAt j o i u).center = (i:ℤ) :=
      (f.passage.identified on inside).2
    rw [loc]
    change (if (i:ℤ) = (Eval.target j.s l:ℤ) then _ else _) = _
    by_cases hit : i = Eval.target j.s l
    · rw [ite_eq_left (by omega)]
      subst i
      exact terminal _ inside (by omega) stop
    obtain ⟨next,lower,upper,one⟩ := closer hit on inRange
    rw [ite_eq_right (by omega)]
    have move : (portsAt j o i u).side (heading D.toTower j.n (portsAt j o i u).center l) =
        j.h (point j o (nextPitch i (Eval.target j.s l))) u := towardFromPass f on inRange inside hit
    rw [move]
    have last : heightAt j o i u ≤ heightAt j o (nextPitch i (Eval.target j.s l)) u+1 :=
      pitch_distance (s:=j.s) (n:=1) (f.passage.strip.rows u inside).2.1 next i on upper lower
    exact ih (hops (nextPitch i (Eval.target j.s l)) (Eval.target j.s l)) (by omega)
      next inside rfl (by omega)

end Ballots
end
end Gacs.Paper.Frontier.WorkBand

#print axioms Gacs.Paper.Frontier.WorkBand.Ballots.broadcastFromPass

namespace Gacs.Paper.Frontier.Cradle.Glass.Soundings.Cove
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Access Live.Desk Live.Parity Template
open scoped Classical Control Template.Eval
open Stage Gap15 Seventeen.Locus Stage.Pending WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter
open WorkBand.Cycle.Shelter.Duet
noncomputable section
set_option maxRecDepth 4600
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.RecoveryWindow}
  {r k : Fin 3} {i : ℕ} {u v t : Time} {s : Six.Schedule e} {p : Duet.Any.Record e r}

open WorkBand.Ballots
/-- During the physical answering window at the bit source. -/
def Printed (p : Duet.Any.Record e r) : Prop :=
  j.proper p.vote.arg ∧
  ∀ l : Eval.Lane, ∀ t ∈ Set.Icc p.a p.b,
    beginAge j.s r ≤ heightAt j e.y (Eval.target j.s l) t →
    heightAt j e.y (Eval.target j.s l) t < endAge j.s r →
    Caller.Field.terminal (Assembly.receiver.design g).toTower j.n
      (j.h (point j e.y (Eval.target j.s l)) t) =
      Eval.expected (WorkBand.issued (Ribbon.receiver305 g) j p.vote.arg) l

theorem registered (hp : Duet.Any.fitsSix e s r p) (yes : clear e i)
    (shown : Printed p) (start : p.a ≤ t) (last : t ≤ s.summit)
    (high : heightAt j e.y i t+1 = j.s.process) :
    (Caller.bank (Ribbon.receiver305 g).frame j.n
      (j.h (point j e.y i) t)).votes.localBits r = Eval.expected (j.U.Tr p.vote.arg).1 := by
  let a := Ribbon.receiver305 g
  refine Eq.trans ?_ (congrArg Eval.expected (WorkBand.Finish.issuedExact a j shown.1))
  funext l
  obtain ⟨width,inside⟩ := WorkBand.fitsLane a j (WorkBand.issued a j p.vote.arg) l
  have on := lt_of_le_of_lt (Nat.le_add_right i _) (Nat.lt_of_succ_lt yes.1.2)
  have space := spanSize j.s r p.run.passage.room
  have right : Eval.target j.s l < j.s.Q := inside
  have hopsBound : Ballots.hops i (Eval.target j.s l) ≤ j.s.Q := by unfold Ballots.hops;omega
  have transmit (τ : Time) := broadcastFromPass (t:=τ) p.run (WorkBand.sized a) on right (shown.2 l)
  change Ballots.bit j e.y i r l t = _
  rcases le_total t p.b with within|later
  · exact transmit _ ⟨start,within⟩ (by omega)
  rw [stored hp yes later last l]
  have high₁ := (prepared hp yes).2.2.2
  exact transmit _ ⟨p.within.2.1.le,le_rfl⟩ (by omega)
#print axioms registered

/-- Both passes read exactly the chosen flight's input. The more recent one
supplies the time from which the protected central pitches stay present. -/
structure Voices (s : Six.Schedule e) (arg : Ten.Input j.U.S) (p : Duet.Any.Record e r) : Prop where
  fit : Duet.Any.fitsSix e s r p
  choice : ∃ m : Fin 3, ∀ k, k ≠ m → ∃ q : Duet.Any.Record e k, Duet.Any.fitsSix e s k q ∧
    q.vote.arg = arg ∧ q.a ≤ p.a

def Shown (s : Six.Schedule e) :=
  ∀ {k} {p : Duet.Any.Record e k}, Duet.Any.fitsSix e s k p → Printed p

variable {arg : Ten.Input j.U.S}

theorem voices (hp : Duet.Any.fitsSix e s r p) (pay : Paid s) :
    ∃ k, ∃ q : Duet.Any.Record e k, Voices s p.vote.arg q := by
  obtain ⟨m,others⟩ := agreeing pay hp
  let k : Fin 3 := if m = 2 then 1 else 2
  have last : k ≠ m ∧ ∀ j : Fin 3, j ≠ m → j ≤ k := by unfold k;fin_cases m <;> decide
  obtain ⟨q,fq,_⟩ := others k last.1
  refine ⟨k,q,fq,m,fun n ne => ?_⟩
  obtain ⟨w,fw,ok⟩ := others n ne
  refine ⟨w,fw,ok,?_⟩
  rw [fw.2.1,fq.2.1]
  rcases (last.2 _ ne).eq_or_lt with eq|lt
  · rw [eq]
  exact ((s.compute n).order.trans (pay.step lt)).le

theorem panel (h : Voices s arg p) (shown : Shown s)
    (yes : clear e i) (time : t ∈ Set.Icc p.a s.summit)
    (old : heightAt j e.y i t + 1 = j.s.process) :
    Live.decision (Caller.bank (Ribbon.receiver305 g).frame j.n (j.h (point j e.y i) t)).votes =
      Eval.marked (j.U.Tr arg).1 := by
  obtain ⟨m,matchers⟩ := h.choice
  apply Decision.marks _ _ m
  intro k ne
  obtain ⟨q,fit,agree,early⟩ := matchers k ne
  have result := registered fit yes (shown fit) (early.trans time.1) time.2 old
  rw [agree] at result
  exact result

theorem voted (h : Voices s arg p) (shown : Shown s)
    (yes : clear e i) (time : t ∈ Set.Ico p.a s.summit)
    (phase : j.s.process ≤ heightAt j e.y i t) :
    (j.cell (j.h (point j e.y i) t)).2.result = Eval.marked (j.U.Tr arg).1 := by
  let y := point j e.y i
  have orig := (prepared h.fit yes).1
  have run := orig.1.during le_rfl time.1 time.2.le
  have on := lt_of_le_of_lt (Nat.le_add_right i _) (Nat.lt_of_succ_lt yes.1.2)
  have small : heightAt j e.y i p.a+1 < j.s.process := by
    have pay := p.run.passage.small on
    have right := (WorkBand.interval j.s r p.run.passage.room).2.2.1
    omega
  have upper : j.s.process < Stage.Ballot.ageAt j y t + 1 := Nat.lt_succ_of_le phase
  obtain ⟨u,v,after,before,call,last,_,result,_⟩ := Stage.Ballot.sourceAt run
    (fun _ d => orig.2.1 _ ⟨d.1,d.2.trans_lt time.2⟩)
    j.s.process 1 (fun q => (j.cell q).2.result)
    (fun u => Live.decision (Caller.bank (Ribbon.receiver305 g).frame j.n (j.h y u)).votes)
    (by
      intro grid k step diff
      obtain ⟨u,act,eq⟩ := PairGrid.active (A:=j.A) grid run step diff
      refine ⟨u,act,eq,fun _ => ?_⟩
      have live : (j.cell (j.h y (grid.date (k+1)))).2.kind = .member :=
        run.live _ ⟨(grid.point step).1,(grid.point step).2.1⟩
      exact Caller.recorded (Ribbon.receiver305 g) j (x:=j.h y u) ⟨_,rfl,act.called⟩
        (live.trans_ne (by decide)))
    small upper
  exact result.symm.trans (panel h shown yes ⟨after.le,call.before.le.trans (before.trans time.2.le)⟩ last)

#print axioms voted

end
end Gacs.Paper.Frontier.Cradle.Glass.Soundings.Cove
namespace Gacs.Paper.Frontier.Cradle.Glass.Soundings.Cove
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Access Live.Desk Live.Parity Template
open scoped Classical Control Template.Eval
open Stage Gap15 Seventeen.Locus Stage.Pending WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter
open WorkBand.Cycle.Shelter.Duet
noncomputable section
set_option maxRecDepth 4600
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.RecoveryWindow}
  {r k : Fin 3} {i : ℕ} {u v t : Time} {s : Six.Schedule e} {p : Duet.Any.Record e r}

open WorkBand.Ballots
/-- Terminal bits at the actual age during the readout part of one intact evaluation. -/
theorem onWriter (s : Six.Schedule e) : Shown s := by
  intro k recd _
  let a := Ribbon.receiver305 g
  let x := recd.vote
  refine ⟨x.clean,?_⟩
  intro l t date low high
  obtain ⟨space,on⟩ := WorkBand.fitsLane a j (WorkBand.issued a j x.arg) l
  obtain ⟨cut,stamp⟩ := x.cutLate on date (le_trans (Nat.le_add_right _ 2) low) high.le
  obtain ⟨label,exp⟩ := Eval.labelled (WorkBand.issued a j x.arg) l
  obtain ⟨idx,val,dig⟩ := WorkBand.controlDig (message a.frame j.n x.arg)
    (machine (Live.Recover.Receiver.literal 305 128)) ⟨_,label⟩
  have wrote := cut.answerFrom (WorkBand.sized a) x.feeds x.beforeInit idx
  rw [stamp,val,←j.gridline] at wrote
  erw [Eval.exact_place space, Nat.add_comm 1]
  exact (WorkBand.terminalScan _ _ _ (wrote.trans (congrArg Nine.binaryLetter dig))).trans exp

#print axioms onWriter

end
end Gacs.Paper.Frontier.Cradle.Glass.Soundings.Cove
