module

public import Gacs.Paper.S17.Lag

/-! Lemma 17.2(4) for §20. Thin a log by the local test of
write equality after an actual read. This is a proof operation,
not an additional operation of the machine. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} (v w : Beam s) {t i j : ℕ}

def ontime (v w : Beam s) (t i : ℕ) := actual v w t i ∧ current v w t i

def effective : Beam s :=
  {v with service := fun t i => decide (ontime v w t i)}

/-- Thinning service leaves lifted ages unchanged. It is a
comparison of the same history, not a different execution. -/
theorem effective_time (t i : ℕ) : timeAt (effective v w) t i = timeAt v t i := by
  induction t with
  | zero => rfl
  | succ t ih => rw [timeAt,timeAt,ih]; rfl

/-- The numerical line is independent of the service flags. -/
theorem effective_line (t : ℕ) : line (effective v w) t = line v t := by
  funext i
  rw [line,effective_time]
  rfl

structure LagCall (v w : Beam s) (t : ℕ) : Prop where
  aligned : contact v w t
  pulses : marked v t
  sameAddr : ∀ i, i ≤ v.d → (v.cell (t+1) i).addr = (v.cell t i).addr
  far : (v.cell (t+1) v.d).age = (v.cell t v.d).age
  localAge : ∀ i, i < v.d →
    (v.cell (t+1) i).age = (v.cell t i).age ∨ actual v w t i

variable {v w}

def intact (v w : Beam s) (t : ℕ) :=
  (∀ k, k ≤ t → eligible v w k) ∧
  ∀ k l, k ≤ l → l ≤ t → ∀ i, i ≤ v.d → line v k i ≤ line v l i

/-- Each actual delayed visit either enables the same finite
write as the present row or leaves the site unchanged. -/
theorem normalized (a : LagCall v w t) (b : intact v w t) :
    Call (effective v w) (effective w v) t := by
  refine ⟨a.aligned,a.pulses,a.sameAddr,?_,?_⟩
  · intro i k g
    by_cases p : i = v.d
    · subst i
      exact a.far
    have m : i < v.d := lt_of_le_of_ne k p
    rcases a.localAge i m with e|u
    · exact e
    have r : ¬current v w t i := by
      intro f
      have d : (effective v w).service t i = true := decide_eq_true ⟨u,f⟩
      exact Bool.noConfusion (d.symm.trans (g.resolve_left p))
    obtain ⟨j,y⟩ := u
    exact (delayed m y (b.1 j y.atMost) (b.1 t le_rfl) (b.2 j t y.atMost le_rfl) r).1
  intro i _ e
  have z : ontime v w t i := of_decide_eq_true e
  obtain ⟨u,r⟩ := z.1
  exact ⟨r.depth,z.2⟩

/-- A stale hold cannot be followed by another stale hold when
the next observation is after the first switch. -/
theorem two_visits {k l : ℕ} (p : i < v.d) (b : intact v w k)
    (x : actual v w t i) (y : Seen v w k i l) (c : t ≤ l)
    (waited : ∀ u, t < u → u < l → (v.cell (u+1) i).age = (v.cell u i).age)
    (place : ∀ u, t ≤ u → u < l → (v.cell (u+1) i).addr = (v.cell u i).addr) :
    ontime v w t i ∨ ontime v w k i := by
  by_cases e : current v w t i
  · exact Or.inl ⟨x,e⟩
  by_cases f : current v w k i
  · exact Or.inr ⟨⟨l,y⟩,f⟩
  obtain ⟨j,r⟩ := x
  have l₀ := y.atMost
  have t₀ := c.trans l₀
  have q := delayed p r (b.1 j (r.atMost.trans t₀)) (b.1 t t₀) (b.2 j t r.atMost t₀) e
  have g := delayed p y (b.1 l l₀) (b.1 k le_rfl) (b.2 l k l₀ le_rfl) f
  have d : line v l i = line v t i := by
    suffices ∀ u, t ≤ u → u ≤ l → line v u i = line v t i from this _ c le_rfl
    intro u h
    induction u, h using Nat.le_induction with
    | base => intro; rfl
    | succ u w ih =>
      intro j
      have addr := place u w j
      have age : (v.cell (u+1) i).age = (v.cell u i).age :=
        (eq_or_lt_of_le w).elim (fun e => e ▸ q.1) (fun e => waited _ e j)
      rw [line,timeAt,age,(offset_zero _ _).mpr rfl,add_zero,← ih (by omega)]
      simp only [line,potential,height,centerDist,addr]
  exact False.elim (g.2.2 (persists p (b.2 t l c l₀) d q.2.1))

end
end Gacs.Paper.Seventeen
