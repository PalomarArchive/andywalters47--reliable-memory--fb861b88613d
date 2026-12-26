module

public import Gacs.Paper.S17.DryDuration

/-! §16.4 across one island. Restrict the ordinary colony to an undamaged interior column with two supporting intervals. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

/-- Closed interval of pitches about a selected index. -/
def around (i m k : ℕ) := i ≤ k+m ∧ k ≤ i+m

def inside (s : Level) (i m : ℕ) := m < i ∧ i+m+1 < s.Q

theorem around.inner (e : inside j.s i m) (w : around i m k) :
    0 < k ∧ k+1 < j.s.Q := by
  unfold inside at e
  unfold around at w
  omega

theorem around.weaken {n : ℕ} (w : around i m k) (l : m ≤ n) : around i n k :=
  ⟨w.1.trans (Nat.add_le_add_left l _),w.2.trans (Nat.add_le_add_left l _)⟩

theorem inside.smaller {s : Level} {n : ℕ} (w : inside s i m) (l : n ≤ m) : inside s i n := by
  unfold inside at *
  omega

/-- Common-period adjacency on this restricted row. There is
no assumption about the pulse or the March counters. -/
structure Strip (j : Stage p d) (x : ℤ) (i m : ℕ) (t : Time) : Prop where
  life : ∀ k, around i m k → member j.A (Nineteen.place j.s x k) t
  edge : ∀ k, around i m k → around i m (k+1) →
    siblings (stateRow j.r j.h x t k) (stateRow j.r j.h x t (k+1)) true
  pair : ∀ k, around i m k → around i m (k+1) →
    common (stateRow j.r j.h x t k) (stateRow j.r j.h x t (k+1))

def cleanStrip (j : Stage p d) (x : ℤ) (i m : ℕ) (a b : Time) :=
  ∀ k, around i m k → ∀ t ∈ Set.Icc a b, guard j.M j.h (Nineteen.place j.s x k) t true

theorem whole_strip (z : inside j.s i m) (g : members j.r j.h x t) : j.Strip x i m t := by
  have tag (k : ℕ) (w : around i m k) : k < j.s.Q :=
    Nat.lt_of_succ_lt (around.inner z w).2
  exact ⟨fun k h => (g.2.2 k (tag _ h)).2,
    fun k _ h => g.1.1.2 k (tag _ h),fun k _ h => g.2.1.2 k (tag _ h)⟩

theorem Strip.shrink {n : ℕ} (z : j.Strip x i m t) (e : n ≤ m) :
    j.Strip x i n t :=
  ⟨fun k h => z.life k (h.weaken e),fun k l r => z.edge k (l.weaken e) (r.weaken e),
    fun k l r => z.pair k (l.weaken e) (r.weaken e)⟩

end Stage

end
end Gacs.Paper.Frontier
