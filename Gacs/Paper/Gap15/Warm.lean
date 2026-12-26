module

public import Gacs.Paper.S17.ClockLog

/-! G → §15.17. A strong sibling link has a full two-dwell prefix. Older observations may be arbitrary, so only later actions are charged to a common grid. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {X Y : ℕ → Marked s} {r : Bool}
    {u v : ℤ} {D : ℕ → Time} {n i k : ℕ} {H : Time}

/-- Each physical column has bounded modular increments, including
the installations already in flight at the beginning. Demand an
actual paired read only after a complete upper dwell. -/
structure Warm (X Y : ℕ → Marked s) (r : Bool) (D : ℕ → Time)
    (H : Time) (n : ℕ) : Prop where
  neighbors : ∀ k ≤ n, Matched (X k).toCell (Y k).toCell r
  fixed : ∀ k < n, (X (k+1)).addr = (X k).addr
  unit : ∀ k < n, |offset (X k).age (X (k+1)).age| ≤ 1
  call : ∀ k < n, D 0 + H ≤ D (k+1) → (X (k+1)).age ≠ (X k).age →
    ∃ i, i ≤ k ∧ k ≤ i+2 ∧ D (k+1) < D (i+1)+H ∧
    (∀ q, i ≤ q → q ≤ k → X q = X i) ∧ CheckedWrite X Y r i k 2

abbrev liftedLevel (X : ℕ → Marked s) (u : ℤ) := levels X (unroll X u)

/-- An individually paid motion is valid against its actual old
neighbor and has the permissions for the overlapping-read lemma. -/
theorem Warm.paid (a : Warm X Y r D H n)
    (p : represents (X 0).toCell u) (q : represents (Y 0).toCell v)
    (e : k < n) (late : D 0 + H ≤ D (k+1))
    (change : liftedLevel X u (k+1) ≠ liftedLevel X u k)
    (joint : ∀ i ≤ k, linked (liftedLevel X u i) (liftedLevel Y v i)) :
    ∃ i, i ≤ k ∧ D (k+1) < D (i+1)+H ∧
      (∀ w, i ≤ w → w ≤ k → liftedLevel X u w = liftedLevel X u k) ∧
      linked (liftedLevel X u (k+1)) (liftedLevel Y v i) ∧
      Permission (negative X) (negative Y) i k 2 (motion (liftedLevel X u) k) := by
  have moved : (X (k+1)).age ≠ (X k).age := by
    intro b
    apply change
    unfold liftedLevel levels height centerDist
    rw [a.fixed k e,unroll,b,(offset_zero _ _).mpr rfl,add_zero]
  obtain ⟨i,l,lag,date,held,action⟩ := a.call k e late moved
  have addr := a.fixed k e
  rw [held _ l le_rfl] at addr
  have read : ∀ w, i ≤ w → w ≤ k → X w = X i ∧ unroll X u w = unroll X u i :=
    fun w z m => ⟨held w z m,unroll_hold z (fun g α β => held g α (β.trans m))⟩
  have test := action.order (a.neighbors _ (l.trans e.le))
    (a.neighbors _ e).this.1 addr l held (u:=u)
  have pay := one_order a.neighbors
    (fun i _ => ⟨residue p i,residue q i⟩) e l lag read addr test (joint _ l)
  refine ⟨i,l,date,?_,pay.1,pay.2.1⟩
  intro w z m
  unfold liftedLevel levels
  rw [(read w z m).1,(read k l le_rfl).1,(read w z m).2,(read k l le_rfl).2]

/-- Lifting does not introduce an extra turn at a serial or
simultaneous switch. The previous link and the two one-step
bounds select the short representative uniquely. -/
theorem Warm.prefix (a : Warm X Y r D H n) (b : Warm Y X (!r) D H n)
    (p : represents (X 0).toCell u) (q : represents (Y 0).toCell v)
    (close : |v-u| ≤ 1) (bound : i ≤ n)
    (joint : ∀ k ≤ i, siblings (X k).toCell (Y k).toCell r) :
    linked (liftedLevel X u i) (liftedLevel Y v i) := by
  have d : |unroll Y v i - unroll X u i| ≤ 1 := by
    induction i with
    | zero => exact close
    | succ k ih =>
      have z := abs_le.mp (ih (Nat.le_of_succ_le bound)
        (fun l h => joint l (Nat.le_succ_of_le h)))
      have x := abs_le.mp (a.unit k bound)
      have y := abs_le.mp (b.unit k bound)
      have room : 10 < s.U := by have := stages s; unfold Level.U; omega
      have h := Fifteen.sibling_offset (joint _ le_rfl)
      have m : |unroll Y v (k+1)-unroll X u (k+1)| ≤ 3 := by
        rw [unroll,unroll,abs_le]
        omega
      rw [abs_le] at m
      rwa [delta_lift (residue p (k+1)) (residue q (k+1)) (by omega) (by omega)] at h
  have size := Fifteen.long_age s
  rw [abs_le] at d
  exact joined_height (a.neighbors _ bound) (residue p i) (residue q i)
    (by omega) (by omega) (joint _ le_rfl)

end
end Gacs.Paper.Seventeen
