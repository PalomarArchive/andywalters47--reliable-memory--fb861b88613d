module

public import Gacs.Paper.Frontier.ReceiptEntry

/-! §§16.4, 19.4. Follow each pitch to the first Compute crossing. No global start date is selected for the sender or its neighbors. The first switch can be carrying an observation from before the low row; its center is still that low-row letter. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section
open Fourteen Fifteen Stage Stage.Ballot
open Systematic
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

namespace Post

structure Read (j : Stage D δ) (o : ℤ) (lo hi : Time) (i : ℕ) (w u t : Time) : Prop where
  start : lo ≤ w
  before : w < t
  endAt : t ≤ hi
  action : PhysicalRead j.A (point j o i) u t
  held : j.h (point j o i) u = j.h (point j o i) w
  early : heightAt j o i u < j.s.compute

theorem reach (b : Stretch j o lo hi pivot) (on : i < j.s.Q)
    (I : Time → Prop) (initial : I lo)
    (hold : ∀ ⦃w t⦄, lo ≤ w → w ≤ t → t ≤ hi →
      j.h (point j o i) t = j.h (point j o i) w → I w → I t)
    (step : ∀ ⦃w u t⦄, Read j o lo hi i w u t → I w → I t) :
    ∃ t ∈ Set.Icc lo hi, heightAt j o i t = j.s.compute ∧ I t := by
  let x := point j o i
  have life : MemberRun j.A x lo hi := b.run on
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x life.first
  by_contra! missed
  have each (k : ℕ) (bound : k ≤ g.n) :
      heightAt j o i (g.date k) < j.s.compute ∧ I (g.date k) := by
    induction k with
    | zero =>
      rw [g.first]
      exact ⟨by have := b.small on; have := compute j.s b.room; omega,initial⟩
    | succ k ih =>
      have prev := Nat.le_of_succ_le bound
      have l := (g.point prev).1
      have r := (g.point bound).2.1
      have c := g.strict _ _ (Nat.lt_succ_self k) bound
      obtain ⟨old,inv⟩ := ih prev
      by_cases e : j.h x (g.date (k+1)) = j.h x (g.date k)
      · refine ⟨?_,hold l c.le r e inv⟩
        exact lt_of_eq_of_lt (congrArg (fun z => (j.A.F z).age.val) e) old
      obtain ⟨u,act,eq⟩ := PairGrid.active (A:=j.A) g life bound e
      have low : heightAt j o i u < j.s.compute :=
        lt_of_eq_of_lt (congrArg (fun z => (j.A.F z).age.val) eq) old
      have up := (ordinary_upper (j.pin_step life g bound)).resolve_right (fun rev =>
        (Ballot.notCut b.strip on b.time _ ⟨(g.point bound).1,r⟩).ne rev.2)
      change heightAt j o i (g.date (k+1)) ≤ heightAt j o i (g.date k)+1 at up
      have next := step ⟨l,c,r,act,eq,low⟩ inv
      have ne : heightAt j o i (g.date (k+1)) ≠ j.s.compute :=
        fun eq => missed _ ⟨(g.point bound).1,r⟩ eq next
      exact ⟨by omega,next⟩
  have h := (each _ le_rfl).1
  rw [g.last] at h
  have high : j.s.process < heightAt j o i hi := Ballot.above b.strip on b.room b.late b.time
  have := stages j.s
  omega

end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading

