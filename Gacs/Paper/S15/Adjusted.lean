module

public import Gacs.Paper.S15.TwoTicks

/-! The adjusted edge of pp.155–156.
Use coordinate steps of one body. Show
the effect of reading only Control-decay,
Purge's guard, and Decay on the first
two positions. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level}

def runAt (u : ℤ → Repair s) (r : ℤ) (k : ℕ) :=
  domain true (fun i => (u (r+i)).toCell) (k+1) ∧
  ∀ i : ℕ, i ≤ k → (u (r+i)).decaying = true ∧ (u (r+i)).healing.val = k-i

def adjustedR (u : ℤ → Repair s) (r : ℤ) :=
  let k := (u r).healing.val
  if runAt u r k then r+k else r

/-- When the printed adjustment test
holds there is exactly one possible size.
It is at most heal-span. -/
theorem run_exact {u : ℤ → Repair s} {r : ℤ} {k : ℕ} (h : runAt u r k) :
    adjustedR u r = r+k ∧ k ≤ healSpan := by
  have l : (u r).healing.val = k := by simpa using (h.2 0 (by omega)).2
  have t := (u r).healing.isLt
  constructor
  · simp [adjustedR,l,h]
  omega

def actualEdge (n : ℕ) : ℤ := if n < 2*p₂ then 0 else 1

variable (a : Age s) (n : ℕ)

/-- Through the prescribed observation
time the actual right edge moves once,
and is always the unique exposed member
of this pair. -/
theorem actual_front (h : n < 4*p₂) (i : ℤ) (b : i ≤ 1) :
    endLive n i ∧ exposed (repairCells (endView a n i)) false ↔ i = actualEdge n := by
  have v : endLive n i ∧ atFront n i ↔ i = actualEdge n := by
    norm_num [endLive,atFront,actualEdge,p₂,p₀,delta,healSpan] at h ⊢
    split_ifs <;> omega
  constructor
  · rintro ⟨d,u⟩
    exact v.mp ⟨d,((exposed_at _ _ _ d b _).mp u).2⟩
  intro e
  obtain ⟨d,t⟩ := v.mpr e
  exact ⟨d,(exposed_at _ _ _ d b _).mpr ⟨rfl,t⟩⟩

/-- The revived site has Healing = 1
until it dies. The second member has
Healing = 0 and both flags are set.
The adjusted endpoint therefore remains
at one for four p₂ calls. -/
theorem adjusted_stays (h : n < 4*p₂) :
    adjustedR (endRow a n) (actualEdge n) = 1 := by
  by_cases e : n < 2*p₂
  · have l : endLive n 0 := by simpa [endLive] using e
    have k : endLive n 1 := by
      norm_num [endLive,p₂,p₀,delta,healSpan] at e ⊢
      omega
    have c : runAt (endRow a n) 0 1 := by
      refine ⟨⟨?_,?_⟩,?_⟩
      · intro i u
        interval_cases i
        · simpa using ((end_alive a n 0 l).2.1.symm ▸
            (show Kind.member.live by simp [Kind.live]) :
              (endRow a n 0).kind.live)
        simpa using ((end_alive a n 1 k).2.1.symm ▸
            (show Kind.member.live by simp [Kind.live]) :
              (endRow a n 1).kind.live)
      · intro i u
        have t : i = 0 := by omega
        subst i
        have m := ((end_pair a n 0 l (by omega) true).mpr (by simpa [sign] using k)).2
        simpa [repairCells,basis,repairActors,endView,atBody,sign] using m
      intro i u
      interval_cases i <;> norm_num [endRow,healSpan,delta]
    rw [actualEdge,ite_eq_left e,(run_exact c).1]
    decide
  have k : endLive n 1 := by
    norm_num [endLive,p₂,p₀,delta,healSpan] at h ⊢
    omega
  have c : runAt (endRow a n) 1 0 := by
    refine ⟨⟨?_,by omega⟩,?_⟩
    · intro i u
      have t : i = 0 := by omega
      subst i
      simp [Kind.live,(end_alive a n 1 k).2.1]
    intro i u
    have t : i = 0 := by omega
    subst i
    simp [endRow]
  rw [actualEdge,ite_eq_right e,(run_exact c).1]
  decide

end
end Gacs.Paper.Fifteen
