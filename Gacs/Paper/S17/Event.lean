module

public import Gacs.Paper.S17.Visits

/-! Lemma 17.2(4). Convert genuine old observations in 10.16(e)
to the integer dates indexing the two shoulders, with all unaffected
local fields held up to the instant of service. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Rob)
variable {s : Level} {S D : Type} {M : Rob S D} {h : History ℤ S}
    {v w : Beam s} {x : ℤ} {i a N n m : ℕ}

structure Column (M : Rob S D) (h : History ℤ S) (x : ℤ) (a N : ℕ) (v w : Beam s)
    (i : ℕ) where
  f : S → Marked s
  depth : S → Bool → Depth
  run : IntervalChecks M h x a (↑(a+N:ℕ))
  disc : discrete h
  letters : ∀ k, k ≤ N → v.cell k i = f (h x (↑(a+k:ℕ)))
  field : ∀ k, k ≤ N → v.depth k i = depth (h x (↑(a+k:ℕ)))
  support : ∀ k, k < N → 1 < (v.depth k i (!v.toward)).val
  assignment : ∀ k, k < N → ∀ u, u ≤ k →
    Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B (atTime h (↑(a+u:ℕ))) x)
      (h x (↑(a+k+1:ℕ))) →
      (v.cell (k+1) i).age = correct (triple v w u i) (v.depth k i)

def orderedVisits (h : History ℤ S) (x : ℤ) (a n m : ℕ) :=
  visit h x a n ∧ n < m ∧ visit h x a m ∧ ∀ k, n < k → k < m → ¬visit h x a k

/-- In a discrete history the first later integer switch is the
first later switch also in the real-time order of §10. -/
theorem order_real (d : discrete h) (b : orderedVisits h x a n m) :
    Seven.nextSwitch h x (↑(a+n+1:ℕ)) (↑(a+m+1:ℕ)) := by
  refine ⟨Nat.cast_lt.mpr (by have := b.2.1; omega),b.2.2.1,?_⟩
  intro y i j
  obtain ⟨k,rfl⟩ := switches_integer d j
  rw [Nat.cast_lt] at i
  by_contra! p
  rw [Nat.cast_lt] at p
  have c := b.2.2.2 (k-(a+1)) (by omega) (by omega)
  apply c
  unfold visit
  rw [show a+(k-(a+1))+1 = k by omega]
  exact j

/-- Between two successive visits all local registers on the
receiver stay fixed. This includes the old depth and sign. -/
theorem own_hold (p : Column M h x a N v w i)
    (b : orderedVisits h x a n m) (e : m < N) {u : ℕ} (z : n < u) (y : u ≤ m) :
    v.cell u i = v.cell (n+1) i ∧ v.depth u i = v.depth (n+1) i := by
  have a₀ := b.2.1
  have l := order_real p.disc b
  have r : h x (↑(a+u:ℕ)) = h x (↑(a+n+1:ℕ)) :=
    throughout p.run.regular l (Nat.cast_le.mpr (by omega)) (Nat.cast_lt.mpr (by omega))
  rw [p.letters _ (by omega),p.letters _ (by omega),p.field _ (by omega),
    p.field _ (by omega),r,show a+(n+1) = a+n+1 by omega]
  exact ⟨rfl,rfl⟩

/-- Every visit after its first earlier switch in the repair
interval uses a projected old neighbourhood no earlier than that
switch, with no skipped changes of its own clock or mark. -/
theorem sees (p : Column M h x a N v w i)
    (b : orderedVisits h x a n m) (e : m < N) :
    ∃ u, n < u ∧ Seen v w m i u := by
  have g := order_real p.disc b
  have nt := b.2.1
  have occ := p.run.occupied _ (Nat.cast_le.mpr (show a ≤ a+n+1 by omega))
    (Nat.cast_le.mpr (by omega))
  have tests := p.run.checks _ (Nat.cast_le.mpr (show a ≤ a+m+1 by omega))
    (Nat.cast_le.mpr (by omega))
  obtain ⟨y,q,l,_,_,j⟩ := observation p.run.passed p.run.regular p.run.finite b.1 g occ tests
  have f : a+n+1 ≤ ⌊y⌋₊ := (Nat.le_floor q.le)
  have d : ⌊y⌋₊ < a+m+1 := by
    have h₀ : y < (↑(a+m+1:ℕ):Time) := lt_of_lt_of_le
      (lt_add_of_pos_right _ (by have := M.P.pos; positivity : 0 < M.P.lower/4)) l
    exact (Nat.floor_lt zero_le).mpr h₀
  let u := ⌊y⌋₊-a
  have t : n < u := by unfold u; omega
  have z : u ≤ m := by unfold u; omega
  have c : ∀ r, u ≤ r → r ≤ m → v.cell r i = v.cell u i :=
    fun r w k => (own_hold p b e (t.trans_le w) k).1.trans (own_hold p b e t z).1.symm
  refine ⟨u,t,z,c,?_,(own_hold p b e nt le_rfl).2.trans (own_hold p b e t z).2.symm,
    p.assignment m e u z ?_,p.support m e⟩
  · suffices ∀ r, u ≤ r → r ≤ m → timeAt v r i = timeAt v u i from this m z le_rfl
    intro r k
    induction r, k using Nat.le_induction with
    | base => intro; rfl
    | succ r k ih =>
      intro l
      rw [timeAt,c (r+1) (by omega) l,c r k (by omega),(offset_zero _ _).mpr rfl,add_zero]
      exact ih (by omega)
  have y₀ : atTime h y = atTime h (↑(a+u:ℕ)) := by
    funext x
    unfold atTime
    rw [p.disc x y,show a+u = ⌊y⌋₊ by unfold u; omega]
  rw [← y₀]
  exact j

end
end Gacs.Paper.Seventeen
