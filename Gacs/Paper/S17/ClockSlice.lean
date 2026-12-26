module

public import Gacs.Paper.S17.ClockRead
public import Gacs.Paper.S17.CounterRecord

/-! 17.2 → physical writer guards. Identify the two old letters used by an asynchronous call and account for a possible earlier pending observation. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene)
variable {s : Level} {S D : Type} {A : Scene s S D} {x y : ℤ} {a b u v t : Time}
    {i j k : ℕ}

namespace PairGrid
variable (p : PairGrid A.h x y a b)

/-- If the physical record changed at the next observation,
some genuine control call used the same center as on the current row. -/
theorem active (r : MemberRun A x a b) (l : k < p.n)
    (m : A.h x (p.date (k+1)) ≠ A.h x (p.date k)) :
    ∃ u, PhysicalRead A x u (p.date (k+1)) ∧ A.h x u = A.h x (p.date k) := by
  obtain ⟨u,d⟩ := p.actual r l m
  refine ⟨u,d,?_⟩
  rcases le_total u (p.date k) with l₀|l₀
  · exact (d.held _ l₀ (p.strict _ _ (Nat.lt_succ_self _) l)).symm
  exact p.seen r.ground.regular.right r.ground.regular.finite l l₀ d.before

/-- The centered input remains the same on the entire pending
interval, with at most two intervening operations at the other
site. The neighbor address is sampled at the real read if the
read is in the interval, and otherwise at the initial date. -/
theorem row_of_read (r : MemberRun A x a b) (s₀ : MemberRun A y a b)
    (ratio : 2*A.M.P.upper ≤ 3*A.M.P.lower)
    (l : k < p.n) (act : PhysicalRead A x u (p.date (k+1))) :
    ∃ j, j ≤ k ∧ k ≤ j+2 ∧ p.date j ≤ max a u ∧ max a u < p.date (j+1) ∧
      (∀ i, j ≤ i → i ≤ k → A.h x (p.date i) = A.h x u) ∧
      A.h y (p.date j) = A.h y (max a u) := by
  have g := r.ground
  have time := max_lt ((p.point l.le).1.trans_lt
    (p.strict _ _ (Nat.lt_succ_self _) l)) act.before
  obtain ⟨j,h,start,stop⟩ := p.floor (le_max_left a u) time
  have v := h.trans_lt l
  have pay := p.two_events s₀ ratio l act ((le_max_right _ _).trans_lt stop)
  refine ⟨j,h,pay,start,stop,?_,(p.swap.seen g.regular.right g.regular.finite v start stop).symm⟩
  intro i ji ik
  rcases le_total u (p.date i) with d|d
  · exact act.held _ d (p.strict _ _ (Nat.lt_succ_of_le ik) l)
  have hi : max a u < p.date (i+1) := stop.trans_le (p.increasing (Nat.succ_le_succ ji))
  exact (p.seen g.regular.right g.regular.finite (ik.trans_lt l) (d.trans (le_max_right _ _)) hi).symm.trans
    (act.held _ (le_max_right _ _) time)

end PairGrid

/-- A last-age write needs only the measured checks missing
from the other two clock rules. In particular the antecedent
of the side test refers to the read row, not the next row. -/
def resetReady {s : Level} (X Y : ℕ → Marked s) (_r : Bool) (j k : ℕ) :=
  (X j).age.val = s.U-1 → (X (k+1)).age.val = 0 → (X j).frozen.val = 0 →
  (X (k+1)).color = (X j).color ∧
    (Y j).kind = .member

variable {X Y : ℕ → Marked s} {C : ℕ → Counter p₁} {r : Bool} {n : ℕ}

/-- Given the active call, every ordinary write is automatically
safe. The free-history test on March follows from its retained
counter, independently of any adjacent cell's phase. -/
theorem ClockAction.measured
    (action : ClockAction (X j) (Y j) (X (k+1)) r (C j))
    (back : ∀ i < n, smallDebt (X i) (X (i+1)) (C i) (C (i+1)))
    (lim : j ≤ n)
    (cut : resetReady X Y r j k) :
    CheckedWrite X Y r j k 2 := by
  cases action with
  | sync m z a b call age => exact .sync m z a b call age
  | march p x y adj due step =>
    have tests := (Thirteen.moves _ _).mp due
    have free := tests.2.1
    rw [x] at free
    exact .march _ p x y adj due step (two_free back lim tests.1 free)
  | finish last reset cold due paid =>
    obtain ⟨same,side⟩ := cut last reset cold
    exact .finish last reset same (paid side) (two_free back lim due cold)

end
end Gacs.Paper.Seventeen
