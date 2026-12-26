module

public import Gacs.Paper.Frontier.WorkBandLink

/-! §19.6. Trace a recorded lane to an actual shift inside its own
capture interval. If the local clock is already past the interval,
use the final effective crossing. Otherwise use the previous call.
Neither case assumes the neighbouring clock has the same age. -/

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
variable (b : Stretch j o lo hi pivot) (eq : Equipped D.toTower v)
  (on : i < j.s.Q) (inRange : Eval.target j.s l < j.s.Q)
include b eq on inRange

theorem stopped (range : w ∈ Set.Icc lo hi) (last : endAge j.s r ≤ heightAt j o i w) :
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
      have p := transition b eq on inRange ⟨late,last⟩
        ⟨(f.point n₀).1,before.trans range.2⟩ read.called r
      change bit j o i r l _ = if heightAt j o i d = phase then _ else bit j o i r l d
      have iff : (beginAge j.s r ≤ heightAt j o i d ∧ heightAt j o i d < endAge j.s r) ↔
          heightAt j o i d = phase := by unfold phase at lower ⊢;omega
      simpa only [iff] using p) early top
  change heightAt j o i d = phase at day
  exact ⟨d,⟨start.le,step.before.le.trans (bound.trans range.2)⟩,by unfold phase at day;omega,
    value.symm⟩

theorem source (date : t ∈ Set.Icc lo hi)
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
    rw [transition b eq on inRange ⟨start,last⟩ date call r,ite_eq_left (by omega)]
  obtain ⟨u,inside,age,bit⟩ := stopped b eq on inRange date late
  exact ⟨u,inside,by unfold hops;omega,by omega,bit⟩

end Ballots
end
end Gacs.Paper.Frontier.WorkBand
