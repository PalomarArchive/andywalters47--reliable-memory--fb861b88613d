module

public import Gacs.Paper.S17.Reads

/-! Lemma 17.2(4) to §20. Turn actual old reads and later
switches into a common row sequence without assuming the
neighbours are unchanged in between. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {v w : Beam s} {T N t i : ℕ}

def pairedVisits (v w : Beam s) (T N : ℕ) :=
  ∀ t, t+T ≤ N → ∀ i, i < v.d → ∃ a b u,
    t ≤ a ∧ a ≤ u ∧ b < t+T ∧ actual v w a i ∧ Seen v w b i u ∧
    (∀ x, a < x → x < u → (v.cell (x+1) i).age = (v.cell x i).age)

structure Logs (v w : Beam s) (T N : ℕ) : Prop where
  faces : w.toward = !v.toward
  opposed : w.rise = !v.rise
  first : -(s.U:ℤ)+2 ≤ line v 0 0 + line w 0 0
  gap : line v 0 0 + line w 0 0 ≤ -3
  meet : ∀ t, t ≤ N → contact v w t
  call : ∀ t, t < N → pending v w t → LagCall v w t ∧ LagCall w v t
  fair : pending v w N → pairedVisits v w T N ∧ pairedVisits w v T N

/-- Given the intact prefix, thinning still provides a valid service
opportunity in each interval with two consecutive observations. -/
theorem fair_read (f : ∀ u, u < N → intact v w u ∧ LagCall v w u)
    (p : pairedVisits v w T N) :
    offered (effective v w) T N := by
  intro t d i k
  change i < v.d at k
  obtain ⟨a,b,u,r,h,l,y,z,m⟩ := p t d i k
  have u₀ := z.atMost
  have g := two_visits k (f b (by omega)).1 y z h m
    (fun n _ w => (f n (by omega)).2.sameAddr i k.le)
  rcases g with g|g
  · exact ⟨a,r,by omega,decide_eq_true g⟩
  exact ⟨b,by omega,l,decide_eq_true g⟩

/-- On a pending run the reduced update advances no more than one
signed age unit and preserves every interior link. -/
theorem continuing (f : intact v w t) (c : LagCall v w t)
    (i : ℕ) (q : i ≤ v.d) :
    line v (t+1) i = ripple (line v t) v.d ((effective v w).service t) i := by
  have k := f.1 t le_rfl
  have g := (normalized c f)
  have y : slope (line (effective v w) t) (effective v w).d := by
    rw [effective_line]
    exact k.2.2.2
  have e := step g k.2.2.1 y (i := i) q
  rw [effective_line,effective_line] at e
  exact e

/-- A genuine pending prefix extends the slope and pointwise
monotonicity bound by one, independently of future reads. -/
theorem preserve (f : intact v w t) (c : LagCall v w t) :
    slope (line v (t+1)) v.d ∧
    ∀ x y, x ≤ y → y ≤ t+1 → ∀ i, i ≤ v.d → line v x i ≤ line v y i := by
  have r := continuing f c
  refine ⟨?_,?_⟩
  · intro j k
    rw [r _ k,r _ k.le]
    exact holds (f.1 t le_rfl).2.2.2 j k
  intro x y l m i p
  by_cases d : y ≤ t
  · exact f.2 x y l d i p
  obtain rfl : y = t+1 := by omega
  by_cases e : x ≤ t
  · rw [r i p]
    exact le_trans (f.2 x t e le_rfl i p) (bound _ _ _ _).1
  rw [show x = t+1 by omega]

/-- Before a real sibling contact, two actual shoulders either
still face an odd defect of at least three or have reached a legal
height edge. The latter is excluded by pending. -/
theorem unresolved (a : intact v w t) (b : intact w v t)
    (p : LagCall v w t) (q : LagCall w v t) (f : w.rise = !v.rise)
    (e : contact v w (t+1)) (g : ¬joinedAt v w (t+1))
    (o : line v t 0 + line w t 0 ≤ -3) :
    line v (t+1) 0 + line w (t+1) 0 ≤ -3 := by
  have l := continuing a p 0 (Nat.zero_le _)
  have r := continuing b q 0 (Nat.zero_le _)
  have d : line v (t+1) 0 + line w (t+1) 0 ≤ 1 := by
    have y := (bound (line v t) v.d ((effective v w).service t) 0).2.1
    have z := (bound (line w t) w.d ((effective w v).service t) 0).2.1
    omega
  by_contra! u
  apply g
  apply adjacent e (represents_line v (t+1) 0) (represents_line w (t+1) 0)
  have z := neighbours e
  unfold line potential signed height at d u
  unfold height
  rw [f] at d u
  cases j : v.rise <;> simp [j] at d u <;> omega

end
end Gacs.Paper.Seventeen
