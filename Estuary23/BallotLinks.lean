module

public import Estuary23.BallotTape

/-! The links argument through the Process boundary, without a later high-clock premise. -/

@[expose] public section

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
variable (b : BallotSpan j o lo hi pivot) (eq : Equipped D.toTower v)
  (on : i < j.s.Q) (inRange : Eval.target j.s l < j.s.Q)

include b on inRange

theorem towardAtVote (inside : u ∈ Set.Icc lo hi) (ne : i ≠ Eval.target j.s l) :
    (portsAt j o i u).side (heading D.toTower j.n (j.h (point j o i) u) l) =
      j.h (point j o (nextPitch i (Eval.target j.s l))) u := by
  have side : position D.toTower j.n (j.h (point j o i) u) = i := (b.identified on inside).2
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
  exact ((b.period 0).port on (closer ne on inRange).1 inside loc).1

theorem protectedAtAtVote (inside : u ∈ Set.Icc lo hi) :
    shield D.toTower j.n (portsAt j o i u) l := by
  intro diff
  have ne : i ≠ Eval.target j.s l := by
    intro eq
    apply diff
    exact (b.identified on inside).2.trans (congrArg Nat.cast eq)
  have move := towardAtVote b on inRange inside ne
  have target : (D.cell j.n (j.h (point j o (nextPitch i (Eval.target j.s l))) u)).2.kind = .member :=
    ((b.strip.rows u inside).2.2 _ (closer ne on inRange).1).2
  rw [←move] at target
  exact target

include eq

theorem transitionAtVote (inside : u ∈ Set.Icc lo hi) (out : t ∈ Set.Icc lo hi)
    (step : Gap15.producedAt j.A (point j o i) u t) (r : Fin 3) :
    bit j o i r l t =
      if beginAge j.s r ≤ heightAt j o i u ∧ heightAt j o i u < endAge j.s r
      then input j o i r l u else bit j o i r l u := by
  have live : (D.cell j.n (j.h (point j o i) t)).2.kind.live := by
    have m : (D.cell j.n (j.h (point j o i) t)).2.kind = .member := (b.identified on out).1
    rw [m];decide
  have update := actual (P:=D.toTower) (n:=j.n) (i:=portsAt j o i u)
    (z:=j.h (point j o i) t) eq.rule step live r l (protectedAtAtVote b on inRange inside)
  change bit j o i r l t = if (Live.clock j.s (heightAt j o i u)).capture r.val then
      input j o i r l u else bit j o i r l u at update
  simpa only [active j.s r b.room] using update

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
variable (b : BallotSpan j o lo hi pivot) (eq : Equipped D.toTower v)
  (on : i < j.s.Q) (inRange : Eval.target j.s l < j.s.Q)
include b eq on inRange

theorem stoppedAtVote (range : w ∈ Set.Icc lo hi) (last : endAge j.s r ≤ heightAt j o i w) :
    ∃ u ∈ Set.Icc lo hi, heightAt j o i u + 1 = endAge j.s r ∧
      bit j o i r l w = input j o i r l u := by
  let x := point j o i
  let phase := endAge j.s r - 1
  have first := spanSize j.s r b.room
  have early : heightAt j o i lo < phase := by
    have h := compute j.s b.room
    have q := b.small on
    unfold phase;omega
  have whole := b.run on
  have life : MemberRun j.A x lo w := ⟨j.ground,range.1,
    fun t e => whole.live _ ⟨e.1,e.2.trans range.2⟩,
    fun t e => whole.tests _ ⟨e.1,e.2.trans range.2⟩⟩
  have safe := fun t (h : t ∈ Set.Icc lo w) =>
    Ballot.notCut b.strip on b.time t ⟨h.1,h.2.trans range.2⟩
  have top : phase < heightAt j o i w := by unfold phase;omega
  obtain ⟨d,e,start,bound,step,day,_,value,_⟩ := Ballot.sourceAt life safe phase 0
    (fun z => held D.toTower j.n z r l) (input j o i r l)
    (by
      intro f h n₀ changed
      obtain ⟨d,read,old⟩ := PairGrid.active (A:=j.A) f life n₀ changed
      refine ⟨d,read,old,?_⟩
      intro lower
      change phase ≤ heightAt j o i d at lower
      have before := (f.point n₀).2.1
      have late : lo ≤ d := by
        by_contra! e
        have same : j.h x lo = j.h x d := read.held _ e.le
          ((f.point n₀.le).1.trans_lt (f.strict _ _ (Nat.lt_succ_self _) n₀))
        apply early.not_ge
        change phase ≤ Ballot.ageAt j x lo
        unfold Ballot.ageAt
        rw [same]
        exact lower
      have dw := read.before.le.trans before
      have last := dw.trans range.2
      have p := transitionAtVote b eq on inRange ⟨late,last⟩
        ⟨(f.point n₀).1,before.trans range.2⟩ read.called r
      change bit j o i r l _ = if heightAt j o i d = phase then _ else bit j o i r l d
      have iff : (beginAge j.s r ≤ heightAt j o i d ∧ heightAt j o i d < endAge j.s r) ↔
          heightAt j o i d = phase := by unfold phase at lower ⊢;omega
      simpa only [iff] using p) early top
  change heightAt j o i d = phase at day
  exact ⟨d,⟨start.le,step.before.le.trans (bound.trans range.2)⟩,by unfold phase at day;omega,
    value.symm⟩

theorem sourceAtVote (date : t ∈ Set.Icc lo hi)
    (high : beginAge j.s r + 2*hops i (Eval.target j.s l) < heightAt j o i t) :
    ∃ u ∈ Set.Icc lo hi,
      beginAge j.s r + 2*hops i (Eval.target j.s l) ≤ heightAt j o i u ∧
      heightAt j o i u < endAge j.s r ∧ bit j o i r l t = input j o i r l u := by
  have budget := spanSize j.s r b.room
  rcases lt_or_ge (heightAt j o i t) (endAge j.s r) with young|late
  · obtain ⟨u,start,order,call,age⟩ := b.previous on date.1 date.2 (by omega)
    have last := order.trans date.2
    have warm := b.heated on start last (by omega)
    have bound : heightAt j o i u ≤ heightAt j o i t :=
      b.strip.monotone on warm.le order date.2
    refine ⟨u,⟨start,last⟩,by omega,by omega,?_⟩
    rw [transitionAtVote b eq on inRange ⟨start,last⟩ date call r,ite_eq_left (by omega)]
  obtain ⟨u,inside,age,bit⟩ := stoppedAtVote b eq on inRange date late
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
variable (b : BallotSpan j o lo hi pivot) (eq : Equipped D.toTower v)
  (on : i < j.s.Q) (inRange : Eval.target j.s l < j.s.Q)
variable {z : Ten.Input j.U.S} (data : Feeds j o lo hi r z)
include b eq data

theorem terminalAtVote (space : Binary.width j.s.next ≤ j.s.Q)
    (inside : t ∈ Set.Icc lo hi)
    (low : beginAge j.s r ≤ heightAt j o (Eval.target j.s l) t)
    (high : heightAt j o (Eval.target j.s l) t < endAge j.s r)
    (here : Eval.target j.s l < j.s.Q) :
    Caller.Field.terminal D.toTower j.n (j.h (point j o (Eval.target j.s l)) t) =
      Eval.expected ((machine v).updated (message D.toTower j.n z)) l := by
  obtain ⟨h,n⟩ := Eval.labelled ((machine v).updated (message D.toTower j.n z)) l
  have c := digitAtVote eq b here inside (le_trans (Nat.le_add_right _ 2) low) high.le data ⟨_,h⟩
  rw [Eval.exact_place space, Nat.add_comm 1]
  exact c.trans n

include inRange on

theorem broadcastAtVote (space : Binary.width j.s.next ≤ j.s.Q)
    (date : t ∈ Set.Icc lo hi)
    (high : beginAge j.s r + 2*hops i (Eval.target j.s l) < heightAt j o i t) :
    bit j o i r l t = Eval.expected ((machine v).updated (message D.toTower j.n z)) l := by
  generalize dist : hops i (Eval.target j.s l) = d at high
  induction d using Nat.strong_induction_on generalizing i t with
  | ind d ih =>
    obtain ⟨u,inside,age,stop,load⟩ := sourceAtVote b eq on inRange date (dist.symm ▸ high)
    rw [load]
    unfold Ballots.input Ballots.copy
    have loc : position D.toTower j.n (portsAt j o i u).center = (i:ℤ) :=
      (b.identified on inside).2
    rw [loc]
    change (if (i:ℤ) = (Eval.target j.s l:ℤ) then _ else _) = _
    by_cases hit : i = Eval.target j.s l
    · rw [ite_eq_left (by omega)]
      subst i
      exact terminalAtVote b eq data space inside (by omega) stop on
    obtain ⟨next,lower,upper,one⟩ := closer hit on inRange
    rw [ite_eq_right (by omega)]
    have move : (portsAt j o i u).side (heading D.toTower j.n (portsAt j o i u).center l) =
        j.h (point j o (nextPitch i (Eval.target j.s l))) u := towardAtVote b on inRange inside hit
    rw [move]
    have last : heightAt j o i u ≤ heightAt j o (nextPitch i (Eval.target j.s l)) u+1 :=
      pitch_distance (s:=j.s) (n:=1) (b.strip.rows u inside).2.1 next i on upper lower
    exact ih (hops (nextPitch i (Eval.target j.s l)) (Eval.target j.s l)) (by omega)
      next inside rfl (by omega)

end Ballots
end
end Gacs.Paper.Frontier.WorkBand
