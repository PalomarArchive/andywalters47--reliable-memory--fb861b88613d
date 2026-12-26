module

public import Gacs.Paper.Frontier.ReceiptAperture

/-! §18.1. Start the common two-bank induction at the later low row. Every nontrivial dependency of a switch lies on a strictly earlier physical grid index. -/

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
theorem since {init : Time} (first : lo ≤ init) (early : v ∈ Set.Icc init hi) (small : heightAt j o i v < j.s.compute)
    (I : Memory → Prop) (start : I (memory j o i init))
    (step : ∀ ⦃w u t⦄, Read j o lo hi i w u t → init ≤ w → t ≤ v → I (memory j o i w) → I (memory j o i t)) :
    I (memory j o i v) := by
  let x := point j o i
  have life := b.run on
  have run : MemberRun j.A x init v := ⟨j.ground,early.1,
    fun _ l => life.live _ ⟨first.trans l.1,l.2.trans early.2⟩,fun _ l => life.tests _ ⟨first.trans l.1,l.2.trans early.2⟩⟩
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
      have low := earlier a j b on (first.trans left) r early.2 small
      have c : Read j o lo hi i (g.date k) u (g.date (k+1)) :=
        ⟨first.trans left,g.strict _ _ (Nat.lt_succ_self _) bound,tail.trans early.2,act,eq,
        lt_of_eq_of_lt (congrArg (fun z => (j.A.F z).age.val) eq) low⟩
      exact step c left tail (ih prev)
  have h := each _ le_rfl
  rw [g.last] at h
  exact h


omit b on in
theorem beforeIndex (call : Read j o lo hi i w u t)
    (different : memory j o i t ≠ memory j o i w) : ⌊u⌋₊ < ⌊t⌋₊ := by
  have h := Nat.floor_mono call.action.before.le
  refine h.lt_of_ne ?_
  intro e
  apply different
  unfold memory
  rw [← call.held]
  rw [j.gridline _ t,j.gridline _ u,e]

end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading

