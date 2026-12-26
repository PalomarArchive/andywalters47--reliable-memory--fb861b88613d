module

public import Gacs.Paper.S17.Roll

/-! Lemma 17.2(1) → §20.2. The actual two-phase 14.3 purge,
including a possibly damaged initial timer and one final
fractional dwell. No synchrony of neighbouring sites is used. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene atCell)
variable {s : Level} {S D : Type} {A : Scene s S D} {I : Set ℤ} {x : ℤ}
    {a T t u : Time} {f : Gap15.Fields A} {n : ℕ}

def neighborsAt (A : Scene s S D) (x : ℤ) (u : Time) :=
  basis (view A.M.L A.F A.M.B (atTime A.h u) x)

/-- The younger side of a genuine work-period turnover
inside the colony can only be a Member. A freshly started
age-zero germ must not suspend Purge by claiming that cut. -/
def supportsAt {s : Level} (u : Ten.Input (Cell s)) (j : Bool) :=
  paired u j ∧ (cutPair (u.side j) u.center → (u.side j).kind = .member)

def protectedNow {s : Level} (x : Cell s) (j : Bool) :=
  (x.kind = .member ∧ endCell j x.toHead) ∨
  (x.kind.extension j ∧ (extension s x.age.val ∨
    (Gap15.growAt s < x.age.val ∧ x.age.val ≤ Gap15.stopAt s))) ∨
  ((∃ k, x.kind = .growth k) ∧ Gap15.stopAt s < x.age.val ∧ endCell j x.toHead) ∨
  (x.kind = .germ ∧ (outward x j ∨ x.addr.val = center s) ∧
    (x.age.val < Gap15.stopAt s ∨ x.addr.val = germEnd s j))

def purgeAt {s : Level} (u : Ten.Input (Cell s)) (d : Bool → Depth) :=
  ∃ j, (u.center.kind.live ∧ ¬supportsAt u j ∧ ¬protectedNow u.center j) ∧
    ((d (!j)).val ≤ delta ∨ u.center.kind ≠ .member ∨
    (u.center.doomed = true ∧ s.U-2*s.Q < u.center.age.val))

/-- A local table projection of 14.2–3. If Purge is active
and the output remains live, that invocation consumed the
next action of its own two-phase timer. -/
structure Purging (A : Scene s S D) where
  phase : S → Counter p₁
  call : ∀ w x z, Ten.produced A.M.L A.M.Tr
    (Ten.neighborhood A.M.L A.M.B w x) z →
    purgeAt (basis (view A.M.L A.F A.M.B w x)) (A.F (w x)).depth →
    (A.F z).kind.live → Fourteen.next (meter A.F phase (w x)) = some (meter A.F phase z)

/-- Every overlong continuous expenditure of the two-phase
14.3 timer is impossible. This includes priority calls from
a decaying edge as well as the short-depth branch. -/
theorem Purging.paid (w : Purging A) (q : IntervalChecks A.M A.h x u t)
    (live : ∀ i, u ≤ i → i ≤ t → (A.F (A.h x i)).kind.live)
    (e : u+266*A.M.P.upper ≤ t)
    (charges : ∀ i z, u ≤ i → i ≤ t → Ten.produced A.M.L A.M.Tr
      (Ten.neighborhood A.M.L A.M.B (atTime A.h i) x) z →
      (A.F z).kind.live → Fourteen.next (meter A.F w.phase (A.h x i)) =
        some (meter A.F w.phase z)) : False := by
  have size : ∀ z, remaining A.F w.phase z ≤ 265 := by
    intro z
    rw [remaining,status]
    split
    · exact (Fourteen.range _ (by decide : 0 < p₁)).2
    exact Nat.zero_le _
  have steps : acts A.M A.h x u t (remaining A.F w.phase) := by
    intro i z l g p
    have c := live i l g
    by_cases y : (A.F z).kind.live
    · right
      have a₀ := charges i z l g p y
      rw [remaining,remaining,status,status,ite_eq_left c,ite_eq_left y]
      change left (meter A.F w.phase z) < left (meter A.F w.phase (A.h x i))
      rw [Fourteen.drops _ (by decide) a₀]
      exact Nat.lt_succ_self _
    left
    simp [remaining,status,rest,y]
  have f₀ := ready q size steps (by norm_num [tau]; exact e)
  have v : (A.F (A.h x t)).kind.live := live t (le_self_add.trans e) le_rfl
  rw [remaining,status,ite_eq_left v] at f₀
  exact Nat.one_ne_zero ((Nat.le_antisymm
    ((Fourteen.range (meter A.F w.phase (A.h x t)) (by decide)).1.trans f₀.le)
    (Nat.zero_le _)))

/-- If the column is still alive after 266 upper periods,
some input in the window did not qualify for Purge. -/
theorem Purging.interrupt (w : Purging A) (q : IntervalChecks A.M A.h x u t)
    (e : u+266*A.M.P.upper ≤ t) :
    ∃ i, u ≤ i ∧ i ≤ t ∧ ¬purgeAt (neighborsAt A x i) (A.F (A.h x i)).depth := by
  by_contra! k
  refine w.paid q (fun i l d => ?_) e (fun i z l d p y => ?_)
  · obtain ⟨_,r,_⟩ := k i l d
    exact r.1
  exact w.call (atTime A.h i) x z p (k i l d) y

/-- A 266-upper interval costs at most 1596 quarter-lower
periods in the real backward computation. -/
theorem Scan.rollback (p : Scan f I a T) (h : a+46*A.M.P.upper ≤ u)
    (k : u ≤ t) (d : t ≤ T) (o : Detached A I a ⟨x,t⟩)
    (y : durable (atCell A ⟨x,t⟩) n) (e : n+1596 ≤ 40000)
    (q : t ≤ u+266*A.M.P.upper) :
    Detached A I a ⟨x,u⟩ ∧
    index (atCell A ⟨x,u⟩).toHead = index (atCell A ⟨x,t⟩).toHead ∧
    durable (atCell A ⟨x,u⟩) (n+1596) := by
  refine p.roll h k d o y e (q.trans (add_le_add_right ?_ _))
  convert mul_le_mul_of_nonneg_left p.ratio (zero_le : (0:Time) ≤ 133) using 1 <;>
    norm_num <;> ring

end
end Gacs.Paper.Seventeen

