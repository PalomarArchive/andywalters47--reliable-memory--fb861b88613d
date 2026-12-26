module

public import Gacs.Paper.Frontier.ChargeBand

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Banks.Patch
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Stage Stage.Ballot
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3900
set_option maxHeartbeats 1350000

variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ} {o : ℤ} {lo hi t v q : Time}
    {i k pivot α β : ℕ} {r : Fin 3}
open Loading.Serving Pulse Pulse.BusRun
open scoped Control
variable {d e n z l : ℕ} {u w : Time}
open Parity.Height Cycle.Deposit

open Gap15 Crossing
variable (b : Zone j o lo hi pivot α β) (on : i < j.s.Q)
include b on

/-- Inherit an invariant at a pitch from any earlier observation. A
stationary call can repeat at any age. A switch reads the actual neighbors
at its own input date, which may precede the preceding grid index. -/
theorem propagate (P : ℕ → Memory → Prop) (first : lo ≤ u)
    (seq : u ≤ t) (last : t ≤ hi)
    (base : P (heightAt j o i u) (memory a j o i u))
    (early : ∀ k ≤ α, ∀ x, P k x)
    (step : ∀ q v, q ∈ Set.Icc lo hi → v ∈ Set.Icc lo hi →
      PhysicalRead j.A (point j o i) q v →
      α ≤ heightAt j o i q →
      heightAt j o i q ≤ heightAt j o i v →
      heightAt j o i v ≤ heightAt j o i q + 1 →
      P (heightAt j o i q) (memory a j o i q) →
      P (heightAt j o i v) (memory a j o i v)) :
    P (heightAt j o i t) (memory a j o i t) := by
  let x := point j o i
  have all := Ballot.column b.strip on b.time
  have span : MemberRun j.A x u t := ⟨j.ground,seq,
    fun d h => all.live _ ⟨first.trans h.1,h.2.trans last⟩,
    fun d h => all.tests _ ⟨first.trans h.1,h.2.trans last⟩⟩
  obtain ⟨grid⟩ := PairGrid.build j.ground.regular.finite x x seq
  have ok (n : ℕ) (lt : n ≤ grid.n) :
      P (heightAt j o i (grid.date n)) (memory a j o i (grid.date n)) := by
    induction n with
    | zero => rw [grid.first]; exact base
    | succ n ih =>
      have le := Nat.le_of_succ_le lt
      specialize ih le
      have old : grid.date n ∈ Set.Icc lo hi :=
        ⟨first.trans (grid.point le).1,(grid.point le).2.1.trans last⟩
      have new : grid.date (n+1) ∈ Set.Icc lo hi :=
        ⟨first.trans (grid.point lt).1,(grid.point lt).2.1.trans last⟩
      by_cases same : j.h x (grid.date (n+1)) = j.h x (grid.date n)
      · unfold heightAt Ballot.ageAt Crossing.memory
        rw [show j.h (point j o i) _ = _ from same]; exact ih
      have up : heightAt j o i (grid.date (n+1)) ≤ heightAt j o i (grid.date n)+1 :=
        (ordinary_upper (j.pin_step span grid lt)).resolve_right
          (fun rev => (Ballot.notCut b.strip on b.time _ new).ne rev.2)
      obtain ⟨q,call,held⟩ := PairGrid.active (A:=j.A) grid span lt same
      have eq : j.h (point j o i) q = j.h (point j o i) (grid.date n) := held
      have age : heightAt j o i q = heightAt j o i (grid.date n) := by
        unfold heightAt Ballot.ageAt; rw [eq]
      have mem : memory a j o i q = memory a j o i (grid.date n) := by
        unfold Crossing.memory;rw [eq]
      by_cases start : α ≤ heightAt j o i q
      · have left : lo ≤ q := by
          by_contra! prior
          have h : j.h (point j o i) lo = j.h (point j o i) q :=
            call.held _ prior.le (old.1.trans_lt (grid.strict _ _ (Nat.lt_succ_self n) lt))
          have l := b.small on
          have atLo : heightAt j o i lo = heightAt j o i q := by
            unfold heightAt Ballot.ageAt; rw [h]
          omega
        have right := call.before.le.trans new.2
        have warm := b.heated on left right start
        apply step q _ ⟨left,right⟩ new call start
          (b.strip.monotone on warm.le call.before.le new.2) (by rwa [age])
        rwa [age,mem]
      exact early _ (by omega) _
  have final := ok grid.n le_rfl
  rwa [grid.last] at final

end
end Gacs.Paper.Frontier.WorkBand.Banks.Patch
