module

public import Gacs.Paper.S17.RidgeOrder

/-! §17.2. Readiness and physical age checks imply retention of the first linked edge. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground)
open Gap15 (Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t b : Time}
    {r : Rims s} {f : Gap15.Fields A} {z : Issuer s A.M} {p : Portal s A.M}
namespace Seam
open Locus
variable {X Y : ℕ → Marked s} {a b : ℕ → ℤ} {r : Bool} {k n i l N : ℕ}

/-- The moving side of a pending command still points toward its observed
peer when the observed ages differ by at most nine along the chosen lifts. -/
theorem points_to (h : Heard X Y a b r 2 N) (d : k < N) (l : i ≤ k)
    (lag : k ≤ i+2) (held : ∀ z, i ≤ z → z ≤ k → X z = X i ∧ a z = a i)
    (e : (X (k+1)).addr = (X i).addr) (p : Order X Y a r i k 2)
    (raw : ¬linked (levels X a i) (levels Y b i) → hadMark X i)
    (bound : |b i - a i| ≤ 9) :
    aims (levels X a) (levels Y b) i k := by
  obtain ⟨eq,z⟩ := held k l le_rfl
  have tilt := as_tilt h d l lag held e p raw
  have main := (tilt.still _ l le_rfl).1
  have change := tilt.change
  unfold aims
  by_cases near : linked (levels X a i) (levels Y b i)
  · have next := (check_order h d l lag held e p near).1
    unfold linked at near next
    omega
  have mark := raw near
  cases p with
  | advance _ _ _ _ _ _ _ free | finish _ _ _ _ _ free =>
    exact False.elim (free i le_rfl le_self_add mark)
  | sync m v here there call age =>
    obtain ⟨P,Q⟩ := h.lifted i (by omega)
    have aim := (aimed _ _ here there call P Q bound).1
    change (if (X i).raise then levels X a i < levels Y b i
      else levels Y b i < levels X a i) at aim
    cases g : (X i).raise
    · rw [g] at aim
      have neg : negative X i := ⟨mark,g⟩
      exact ⟨fun start => False.elim (tilt.plus start neg),fun _ => aim⟩
    rw [g] at aim
    exact ⟨fun _ => aim,fun start => False.elim (Bool.noConfusion (g.symm.trans (tilt.minus start).2))⟩

variable {α β : ℤ}

/-- A vertical age lift moves by at most one per observed index. -/
theorem bound_move (h : Heard X Y (unroll X α) (unroll Y β) r 2 N)
    (f : CheckedColumn X Y r 2 N) (l : i ≤ k) (t : k ≤ N) :
    |unroll X α k - unroll X α i| ≤ (k:ℤ)-i := by
  induction k,l using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    have prev := abs_le.mp (ih (by omega))
    have jump : |unroll X α (n+1) - unroll X α n| ≤ 1 := by
      have step : levels X (unroll X α) (n+1) = levels X (unroll X α) n ∨
          levels X (unroll X α) (n+1) = levels X (unroll X α) n + 2 ∨
          levels X (unroll X α) (n+1) = levels X (unroll X α) n - 2 := by
        by_cases eq : levels X (unroll X α) (n+1) = levels X (unroll X α) n
        · exact .inl eq
        obtain ⟨j,g,_,held,e,p⟩ := h.writes n t eq
        obtain ⟨z,w⟩ := held n g le_rfl
        exact .inr ((order_motion p w z e).imp And.left And.left)
      unfold levels height centerDist at step
      rw [f.fixed n t] at step
      rw [abs_le]
      omega
    rw [abs_le] at jump ⊢
    omega

/-- The current lifted link bounds the age difference back to each
pending read, including across a real Finish. -/
theorem close_before (h : Heard X Y (unroll X α) (unroll Y β) r 2 N)
    (g : Heard Y X (unroll Y β) (unroll X α) (!r) 2 N)
    (f : CheckedColumn X Y r 2 N) (f' : CheckedColumn Y X (!r) 2 N)
    (far : n < N) (l : i ≤ n) (d : n ≤ i+2)
    (present : linked (liftedLevel X α n) (liftedLevel Y β n)) :
    |unroll Y β i - unroll X α i| ≤ 9 := by
  have size := neighbours (h.neighbors _ far.le)
  have left := abs_le.mp (bound_move h f l far.le)
  have right := abs_le.mp (bound_move g f' l far.le)
  unfold linked liftedLevel levels height at present
  rw [abs_le]
  omega

end Seam

end
end Gacs.Paper.Seventeen
