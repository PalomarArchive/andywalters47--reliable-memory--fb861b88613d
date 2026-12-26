module

public import Gacs.Paper.Gap15.ClockVoteCall

/-! G · §16.4 → §§19–20. For a register freely writable before a threshold and preserved after it, a surviving value comes from a real effective crossing. The proof allows repeated calls, freezes and backward steps. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

open Fifteen Gap15

namespace Ballot
variable {j} {i : ℕ} {d : Bool}

/-- Retrieve the last effective write of a register, allowing repeated
calls at the threshold, freezes, backward unit changes and clipped reads. -/
theorem sourceAt {α : Type} (r : MemberRun j.A x a b)
    (safe : ∀ t ∈ Set.Icc a b, ageAt j x t < j.s.U-1)
    (phase δ : ℕ) (read : j.L.S → α) (input : Time → α)
    (calls : ∀ (g : PairGrid j.A.h x x a b) {i}, i < g.n →
      j.h x (g.date (i+1)) ≠ j.h x (g.date i) →
      ∃ t, PhysicalRead j.A x t (g.date (i+1)) ∧ j.h x t = j.h x (g.date i) ∧
      (phase ≤ ageAt j x t + δ → read (j.h x (g.date (i+1))) =
        if ageAt j x t + δ = phase then input t else read (j.h x t)))
    (low : ageAt j x a + δ < phase) (high : phase < ageAt j x b + δ) :
    ∃ u v, a < u ∧ v ≤ b ∧ PhysicalRead j.A x u v ∧ ageAt j x u + δ = phase ∧ ageAt j x v + δ = phase+1 ∧
      input u = read (j.h x b) ∧ read (j.h x v) = read (j.h x b) := by
  let touch := fun t => read (j.h x t)
  let actual := fun t d => ∃ u v, a < u ∧ v ≤ t ∧ PhysicalRead j.A x u v ∧
    ageAt j x u + δ = phase ∧ ageAt j x v + δ = phase+1 ∧ input u = d ∧ touch v = d
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x r.first
  have advance (i : ℕ) (on : i ≤ g.n) (late : phase < ageAt j x (g.date i)+δ) :
      actual (g.date i) (touch (g.date i)) := by
    induction i with
    | zero =>
      rw [g.first] at late
      exact False.elim (late.asymm low)
    | succ i ih =>
      have prev := Nat.le_of_succ_le on
      have tick := g.strict i (i+1) (Nat.lt_succ_self _) on
      have carry (past : phase < ageAt j x (g.date i)+δ)
          (eq : touch (g.date (i+1)) = touch (g.date i)) :
          actual (g.date (i+1)) (touch (g.date (i+1))) := by
        obtain ⟨u,v,lo,hi,c⟩ := ih prev past
        exact ⟨u,v,lo,hi.trans tick.le,eq.symm ▸ c⟩
      by_cases same : j.h x (g.date (i+1)) = j.h x (g.date i)
      · apply carry
        · unfold ageAt at late ⊢;rwa [same] at late
        · unfold touch;rw [same]
      obtain ⟨w,call,hold,write⟩ := calls g on same
      have cur : ageAt j x w = ageAt j x (g.date i) := by unfold ageAt;rw [hold]
      have up := (ordinary_upper (j.pin_step r g on)).resolve_right (fun rev =>
        (safe _ ⟨(g.point on).1,(g.point on).2.1⟩).ne rev.2)
      change ageAt j x (g.date (i+1)) ≤ ageAt j x (g.date i)+1 at up
      specialize write (by omega)
      by_cases decision : ageAt j x w + δ = phase
      · rw [ite_eq_left decision] at write
        have start : a < w := by
          by_contra! old
          have fix : j.h x a = j.h x w := call.held a old ((g.point prev).1.trans_lt tick)
          unfold ageAt at low decision
          rw [fix,decision] at low
          exact lt_irrefl _ low
        exact ⟨w,_,start,le_rfl,call,decision,by omega,write.symm,rfl⟩
      rw [ite_eq_right decision] at write
      rw [cur] at decision
      apply carry (by omega)
      unfold touch
      rwa [hold] at write
  have end' := advance g.n le_rfl (g.last.symm ▸ high)
  rwa [g.last] at end'

end Ballot
end Stage

end
end Gacs.Paper.Frontier
