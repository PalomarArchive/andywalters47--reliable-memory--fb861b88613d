module

public import Gacs.Paper.S15.Watch

/-! Exact timer states in the Purge calculation
of p.148. Execution is synchronous with upper and
lower dwell periods both one. The only projected
updates here are Watch-depth, Purge and Die. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} (a : Age s) (n : ℕ) (z : ℤ)

def stripTimer :=
  iterateDie (fresh p₁) (n+264-expires z)

/-- Initially every member of the fragment
has the ordinary unticked death timer. -/
theorem fresh_strip (h : survives 0 z) : stripTimer 0 z = some (fresh p₁) := by
  have k : 0 < expires z := h
  unfold expires at k
  rw [stripTimer,show 0+264-expires z = 0 by unfold expires; omega]
  rfl

/-- Exactly the surviving sites still have
an active timer. -/
theorem timer_out : stripTimer n z = none ↔ ¬survives n z := by
  rw [stripTimer,purge_cost,survives]
  omega

/-- For every live site the next timer is
exactly one action of the printed 14.3 and 14.2
on the actual row. An unexposed timer is fresh. -/
theorem strip_clock (h : survives n z) :
    stripTimer (n+1) z =
      if purge (atStrip a n z) (stripDepth a n z) then
        (stripTimer n z).bind next else some (fresh p₁) := by
  split
  · rename_i g
    have l := (strip_purge _ _ _ h).mp g
    rw [stripTimer,show n+1+264-expires z = (n+264-expires z)+1 by omega,iterateDie]
    rfl
  rename_i g
  have l := (strip_purge a _ _ h).not.mp g
  rw [stripTimer,show n+1+264-expires z = 0 by omega]
  rfl

/-- The projected next cell as well as its
timer satisfies the literal death rule whenever
the Purge guard holds. Otherwise the cell is
unchanged and its timer is untouched and fresh. -/
theorem strip_step (h : survives n z) :
    ∃ x, stripTimer n z = some x ∧
      (strip a (n+1) z,stripTimer (n+1) z) =
      if purge (atStrip a n z) (stripDepth a n z) then dieAction (strip a n z) x
      else (strip a n z,some (fresh p₁)) := by
  have q := strip_clock a n z h
  cases k : stripTimer n z with
  | none => exact False.elim ((timer_out n z).mp k h)
  | some x =>
    refine ⟨x,rfl,?_⟩
    rw [k] at q
    split
    · rename_i e
      simp only [e,ite_true,Option.bind_some] at q
      rw [dieAction]
      cases j : next x with
      | none =>
        rw [j] at q
        have b := (timer_out _ _).mp q
        simp [strip,b,h,q]
      | some y =>
        rw [j] at q
        have b : survives (n+1) z := by
          by_contra m
          rw [(timer_out _ _).mpr m] at q; contradiction
        simp [strip,b,h,q]
    · rename_i e
      have b : survives (n+1) z := by
        have r := (strip_purge a _ _ h).not.mp e
        unfold survives
        omega
      simp [e] at q
      simp [strip,b,h,q]

/-- At the center of this fragment, four
times (15.2) plus one step still do not suffice.
The exact first deletion time is 2112 steps.
This is a failure of the stated Purge-only cost
calculation, without a full colony trajectory. -/
theorem purge_miss :
    (strip a (4*((delta+1)*(p₀+1))+1) 0).kind.live ∧
    (∀ k < 2112, (strip a k 0).kind.live) ∧
    (strip a 2112 0).kind = .latent := by
  refine ⟨(strip_live ..).mpr (by unfold survives; decide),fun _ b => (strip_live ..).mpr b,?_⟩
  rw [strip,ite_eq_right (show ¬survives 2112 0 by unfold survives; decide)]
  rfl

end
end Gacs.Paper.Fifteen
