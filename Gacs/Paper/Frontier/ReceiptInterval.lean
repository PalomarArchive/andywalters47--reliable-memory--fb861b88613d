module

public import Gacs.Paper.Frontier.ReceiptPairing

/-! §19.4. Transport any bank invariant to a staggered checkpoint and a second invariant from that checkpoint to the actual first Compute call. The latter can still complete an earlier pending read. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section
variable {both : Bool}
open Fourteen Fifteen Stage Stage.Ballot
open Systematic
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

open Caller.Field
namespace Post

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
variable (b : ReceiverSpan j o lo hi pivot both) (on : i < j.s.Q)

variable {v : Time}
include b on
theorem through (early : v ∈ Set.Icc lo hi) (small : heightAt j o i v < j.s.compute)
    (I : Memory → Prop) (start : I (memory j o i lo))
    (step : ∀ ⦃w u t⦄, Read j o lo hi i w u t → t ≤ v → I (memory j o i w) → I (memory j o i t)) :
    I (memory j o i v) := by
  let x := point j o i
  have life := b.run on
  have run : MemberRun j.A x lo v := ⟨j.ground,early.1,
    fun _ l => life.live _ ⟨l.1,l.2.trans early.2⟩,fun _ l => life.tests _ ⟨l.1,l.2.trans early.2⟩⟩
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x early.1
  have each (k : ℕ) (bound : k ≤ g.n) : I (memory j o i (g.date k)) := by
    induction k with
    | zero => rw [g.first]; exact start
    | succ k ih =>
      have prev := Nat.le_of_succ_le bound
      by_cases stay : j.h x (g.date (k+1)) = j.h x (g.date k)
      · have eq : memory j o i (g.date (k+1)) = memory j o i (g.date k) :=
          congrArg (Caller.bank a.frame j.n) stay
        rw [eq]
        exact ih prev
      obtain ⟨u,act,eq⟩ := PairGrid.active (A:=j.A) g run bound stay
      have left := (g.point prev).1
      have r := (g.point prev).2.1
      have tail := (g.point bound).2.1
      have low := earlier a j b on left r early.2 small
      have c : Read j o lo hi i (g.date k) u (g.date (k+1)) :=
        ⟨left,g.strict _ _ (Nat.lt_succ_self _) bound,tail.trans early.2,act,eq,
        lt_of_eq_of_lt (congrArg (fun z => (j.A.F z).age.val) eq) low⟩
      exact step c tail (ih prev)
  have h := each _ le_rfl
  rw [g.last] at h
  exact h

theorem onward
    (early : v ∈ Set.Icc lo hi) (small : heightAt j o i v < j.s.compute)
    (I : Memory → Prop) (start : I (memory j o i v))
    (step : ∀ ⦃w u t⦄, Read j o lo hi i w u t → v ≤ w → I (memory j o i w) → I (memory j o i t)) :
    ∃ t ∈ Set.Icc lo hi, heightAt j o i t = j.s.compute ∧ I (memory j o i t) := by
  let x := point j o i
  have span := b.run on
  have life : MemberRun j.A x v hi := ⟨j.ground,early.2,
    fun _ m => span.live _ ⟨early.1.trans m.1,m.2⟩,
    fun _ m => span.tests _ ⟨early.1.trans m.1,m.2⟩⟩
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x life.first
  by_contra! missed
  have each (k : ℕ) (bound : k ≤ g.n) :
      heightAt j o i (g.date k) < j.s.compute ∧ I (memory j o i (g.date k)) := by
    induction k with
    | zero =>
      rw [g.first]
      exact ⟨small,start⟩
    | succ k ih =>
      have prev := Nat.le_of_succ_le bound
      have l := (g.point prev).1
      have r := (g.point bound).2.1
      have c := g.strict _ _ (Nat.lt_succ_self k) bound
      obtain ⟨old,inv⟩ := ih prev
      by_cases e : j.h x (g.date (k+1)) = j.h x (g.date k)
      · refine ⟨?_,?_⟩
        exact lt_of_eq_of_lt (congrArg (fun z => (j.A.F z).age.val) e) old
        unfold memory at *
        rw [e]
        exact inv
      obtain ⟨u,act,eq⟩ := PairGrid.active (A:=j.A) g life bound e
      have low : heightAt j o i u < j.s.compute :=
        lt_of_eq_of_lt (congrArg (fun z => (j.A.F z).age.val) eq) old
      have up := (ordinary_upper (j.pin_step life g bound)).resolve_right (fun rev =>
        (Ballot.notCut b.strip on b.time _ ⟨early.1.trans (g.point bound).1,r⟩).ne rev.2)
      change heightAt j o i (g.date (k+1)) ≤ heightAt j o i (g.date k)+1 at up
      have next := step ⟨early.1.trans l,c,r,act,eq,low⟩ l inv
      have ne : heightAt j o i (g.date (k+1)) ≠ j.s.compute :=
        fun eq => missed _ ⟨early.1.trans (g.point bound).1,r⟩ eq next
      exact ⟨by omega,next⟩
  have h := (each _ le_rfl).1
  rw [g.last] at h
  have high := b.past on
  have := stages j.s
  omega

end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading

