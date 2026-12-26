module

public import Gacs.Paper.Time19.LaterAct

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Pending WorkBand
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
noncomputable section

variable {D : Design} {δ : ℝ} {j : Stage D δ} {o : ℤ}
  {lo hi t v w q r z a u : Time} {pivot : ℕ}
variable {g : Goal} {j : Stage (installed g) g.val} {i : ℕ} {k y : Time}
    (b : Stretch j o lo hi pivot) (h : Later j o lo hi i k t y)

include b h

theorem Later.remember (dt : v ∈ Set.Icc lo hi) (bound : heightAt j o 0 v < endAge j.s) :
    let x := WorkBand.point j o 0
    accurate j (j.L.L.rand (j.h o t)) y v (j.h x v) := by
  intro x
  let bit := j.L.L.rand (j.h o t)
  have stamp : switch j.h x y := by unfold x;rw [zeroPoint];exact h.read.2.1
  have on : 0 < j.s.Q := by have := (stages j.s).1;omega
  have life := b.run on
  have run : MemberRun j.A x lo v :=
    ⟨j.ground,dt.1,fun y d => life.live _ ⟨d.1,d.2.trans dt.2⟩,
      fun y d => life.tests _ ⟨d.1,d.2.trans dt.2⟩⟩
  have tiny : heightAt j o 0 lo < start j.s := by
    have a := b.small on
    have h := WorkBand.compute j.s b.room
    have r := originTime j.s
    have q := (stages j.s).1
    omega
  obtain ⟨d⟩ := PairGrid.build j.ground.regular.finite x x run.first
  have ok (i : ℕ) (slot : i ≤ d.n) : accurate j bit y (d.date i) (j.h x (d.date i)) := by
    induction i with
    | zero =>
      rw [d.first]
      unfold x; rw [zeroPoint]
      rw [atRoot] at tiny
      exact h.low b (dt.1.trans dt.2) tiny.le
    | succ i ih =>
      have prev := Nat.le_of_succ_le slot
      specialize ih prev
      by_cases same : j.h x (d.date (i+1)) = j.h x (d.date i)
      · rw [same]
        exact ih.shift (sameDate d slot stamp j.ground.regular.right j.ground.regular.finite same)
      by_cases cold : heightAt j o 0 (d.date (i+1)) ≤ start j.s
      · have eqx (date : Time) : j.h x date = j.h o date := by unfold x;rw [zeroPoint]
        rw [eqx]
        rw [atRoot] at cold
        exact h.low b ((d.point slot).2.1.trans dt.2) cold
      obtain ⟨q,call,hold⟩ := PairGrid.active (A:=j.A) d run slot same
      have eq : j.h x q = j.h x (d.date i) := hold
      have day : heightAt j o 0 q = heightAt j o 0 (d.date i) := by
        change Ballot.ageAt j x q = Ballot.ageAt j x _
        unfold Ballot.ageAt
        rw [eq]
      have dv : d.date (i+1) ∈ Set.Icc lo hi := ⟨(d.point slot).1,(d.point slot).2.1.trans dt.2⟩
      have jump := (ordinary_upper (j.pin_step run d slot)).resolve_right (fun rev =>
        (Ballot.notCut b.strip on b.time _ dv).ne rev.2)
      change heightAt j o 0 (d.date (i+1)) ≤ heightAt j o 0 (d.date i) + 1 at jump
      have hot : start j.s ≤ heightAt j o 0 q := by omega
      have after : lo ≤ q := by
        by_contra! rev
        have hit : j.h x lo = j.h x q :=
          call.held _ rev.le ((d.point prev).1.trans_lt (d.strict i _ (Nat.lt_succ_self _) slot))
        have equal : heightAt j o 0 lo = heightAt j o 0 q := by
          change Ballot.ageAt j x lo = Ballot.ageAt j x _
          unfold Ballot.ageAt
          rw [hit]
        omega
      have last := call.before.le.trans dv.2
      have warm := b.heated on after last ((originTime j.s).trans hot)
      have old : heightAt j o 0 q < endAge j.s :=
        lt_of_le_of_lt (b.strip.monotone on warm.le
          (call.before.le.trans (d.point slot).2.1) dt.2) bound
      have stamped := PairGrid.changes (A:=j.A) d run slot same
      have previous := ih.shift (readDate d slot stamp call.before (call.stable _))
      rw [←eq] at previous
      exact h.act b ⟨after,last⟩ dv call stamped hot old previous
  have final := ok d.n le_rfl
  rw [d.last] at final
  exact final


omit b h in
theorem holdLater : HoldLater := by
  intro g j o lo hi pivot i k t y b h v dt early last
  have kept := h.remember b dt last
  rw [atRoot] at early
  have w := kept.2 (h.beyond b dt.1 early)
  rw [zeroPoint] at w
  change (Frontier.Caller.bank (Ribbon.receiver305 g).frame j.n (j.h (WorkBand.point j o 0) v)).retained = _
  rw [zeroPoint]
  exact congrArg Prod.snd w

end
end Gacs.Paper.Frontier.Time19
