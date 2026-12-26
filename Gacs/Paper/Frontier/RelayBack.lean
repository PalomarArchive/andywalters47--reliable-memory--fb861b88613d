module

public import Gacs.Paper.Frontier.RelayPhysicalGoal

/-! Adapt the last-write argument of WorkBandSource to passages
that begin inside Compute. The proof only needs heat before the
particular job. It does not require a clean work-period start. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading.Adj
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section
open Fourteen Fifteen Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o : ℤ} {lo hi v t : Time} {pivot i k h : ℕ} {r : Fin 3} {d : Bool}

variable {α : Type} {w : Time}
variable (b : Passage j o lo hi pivot r)
    (short : ∀ i < j.s.Q, heightAt j o i lo + 7000 < h) (on : i < j.s.Q)
include b short on
theorem back (range : w ∈ Set.Icc lo hi) (phase : ℕ)
    (first : h ≤ phase) (enough : phase < heightAt j o i w)
    (read : j.L.S → α) (input : Time → α)
    (rule : ∀ ⦃u t : Time⦄, lo < u → t ≤ hi →
      PhysicalRead j.A (point j o i) u t →
      phase ≤ heightAt j o i u → heightAt j o i u ≤ heightAt j o i w →
      read (j.h (point j o i) t) =
        if heightAt j o i u = phase then input u else read (j.h (point j o i) u)) :
    ∃ u t, lo < u ∧ t ≤ w ∧ PhysicalRead j.A (point j o i) u t ∧
      heightAt j o i u = phase ∧ heightAt j o i t = phase+1 ∧
      read (j.h (point j o i) w) = input u ∧
      read (j.h (point j o i) w) = read (j.h (point j o i) t) := by
  let x := point j o i
  have early : heightAt j o i lo < phase := by have := short i on; omega
  have whole := b.run on
  have life : MemberRun j.A x lo w := ⟨j.ground,range.1,
    fun t e => whole.live _ ⟨e.1,e.2.trans range.2⟩,
    fun t e => whole.tests _ ⟨e.1,e.2.trans range.2⟩⟩
  have safe := fun t (h : t ∈ Set.Icc lo w) =>
    Ballot.notCut b.strip on b.time t ⟨h.1,h.2.trans range.2⟩
  obtain ⟨u,t,lu,tw,op,before,after,hit,kept⟩ := Ballot.sourceAt life safe phase 0 read input
    (by
      intro f h l changed
      obtain ⟨d,act,old⟩ := PairGrid.active (A:=j.A) f life l changed
      refine ⟨d,act,old,?_⟩
      intro lower
      change phase ≤ heightAt j o i d at lower
      have before := (f.point l).2.1
      have late : lo < d := by
        by_contra! e
        have same : j.h x lo = j.h x d := act.held _ e
          ((f.point l.le).1.trans_lt (f.strict _ _ (Nat.lt_succ_self _) l))
        apply early.not_ge
        change phase ≤ Ballot.ageAt j x lo
        unfold Ballot.ageAt
        rw [same]
        exact lower
      have dw := act.before.le.trans before
      have last := dw.trans range.2
      have warm : EarlyStrip.margin j lo < d := by
        by_contra! bad
        have max := b.drift (k:=2820) on le_rfl late.le last (by rw [Nat.cast_ofNat];exact bad)
        have := short i on
        omega
      exact rule late (before.trans range.2) act lower
        (b.strip.monotone on warm.le dw range.2)) early enough
  exact ⟨u,t,lu,tw,op,before,after,hit.symm,kept.symm⟩

omit short in
theorem neighbors (w : Time) (mem : w ∈ Set.Icc lo hi) (k : ℕ) (stamp : heightAt j o i w = h+k)
    (a : Bool) (_pos : a = false → 0 < i) (side : RelayVote.here i a < j.s.Q) :
    ∃ z, spotted j o lo hi h (RelayVote.here i a) z w ∧ k ≤ z+1 ∧ z ≤ k+1 := by
  refine ⟨_,⟨mem,rfl⟩,?_⟩
  have x : i ≤ RelayVote.here i a+1 := by unfold RelayVote.here;split <;> omega
  have y : RelayVote.here i a ≤ i+1 := by unfold RelayVote.here;split <;> omega
  have row := (b.strip.rows w mem).2.1
  have p : heightAt j o i w ≤ heightAt j o (RelayVote.here i a) w + 1 :=
    pitch_distance (s:=j.s) (n:=1) row side i on (by omega) (by omega)
  have q : heightAt j o (RelayVote.here i a) w ≤ heightAt j o i w + 1 :=
    pitch_distance (s:=j.s) (n:=1) row on _ side (by omega) (by omega)
  omega
end
end Gacs.Paper.Frontier.WorkBand.Loading.Adj
