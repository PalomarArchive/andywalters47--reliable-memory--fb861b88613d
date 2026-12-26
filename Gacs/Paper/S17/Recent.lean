module

public import Gacs.Paper.S17.Writers

/-! Lemma 17.2, persistence for §20.2. An overlapping read
of a negative Frozen mark cannot be followed immediately by
a March or retained Finish changing the lifted age. Bound the
number of visits by the measured lower dwell. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Rob Input)
variable {s : Level} {S D : Type} {M : Rob S D} {h : History ℤ S} {x : ℤ}
    {a i j k N H r u : ℕ} {y : ℕ → Marked s} {w : ℕ → Counter p₁}

/-- Two actual visits of one occupied site, even nonconsecutive,
are separated by the lower dwell of the medium. -/
theorem visits_apart (p : IntervalChecks M h x a (↑(a+N:ℕ))) (d : discrete h)
    (l : i < j) (m : j < N) (r : visit h x a i) (q : visit h x a j) :
    (i:Time)+M.P.lower ≤ (j:Time) := by
  have b : ∃ y, i < y ∧ y ≤ j ∧ visit h x a y := ⟨j,l,le_rfl,q⟩
  obtain ⟨t,v,f⟩ := Nat.find_spec b
  have g : orderedVisits h x a i (Nat.find b) := by
    refine ⟨r,t,f,?_⟩
    intro z y h₀ g₀
    exact h₀.not_ge (Nat.find_min' b ⟨y,h₀.le.trans v,g₀⟩)
  have o := p.occupied _ (Nat.cast_le.mpr (show a ≤ a+i+1 by omega))
    (Nat.cast_le.mpr (by omega))
  have c := p.checks _ (Nat.cast_le.mpr (show a ≤ a+Nat.find b+1 by omega))
    (Nat.cast_le.mpr (by omega))
  have z := lower p.passed r (order_real d g) o (own_guard _ c)
  push_cast at z
  have e : (Nat.find b:Time) ≤ (j:Time) := Nat.cast_le.mpr v
  simp only [← NNReal.coe_le_coe,NNReal.coe_add] at z e ⊢
  linarith

/-- In one upper period there are at most two visits, counting
the possibly immediate switch at the left end. -/
theorem at_most_two (p : IntervalChecks M h x a (↑(a+N:ℕ))) (d : discrete h)
    (q : (H:Time) < 2*M.P.lower) (l : i < j) (m : j < k) (g : k < N)
    (b : k ≤ i+H) (r : visit h x a i) (e : visit h x a j) (f : visit h x a k) : False := by
  have x₀ := visits_apart p d l (m.trans g) r e
  have x₁ := visits_apart p d m g e f
  have v : (k:Time) ≤ (i:Time) + H := by exact_mod_cast b
  simp only [← NNReal.coe_le_coe,← NNReal.coe_lt_coe,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat] at *
  linarith

structure Watch (h : History ℤ S) (x : ℤ) (a N : ℕ)
    (y : ℕ → Marked s) (w : ℕ → Counter p₁) : Prop where
  stopped : ∀ i, i < N → ¬visit h x a i → y (i+1) = y i ∧ w (i+1) = w i
  tick : ∀ i, i < N → visit h x a i →
    (w i).val ≤ (w (i+1)).val + 1 ∧ ((y i).frozen.val ≠ 0 → pause ≤ (w (i+1)).val)

/-- The active rule supplies exactly the two countdown facts for
a blocked member, even on a stale observation of the neighbours. -/
theorem watch_tick (u : Input (Cell s)) (z : Counter p₁) :
    z.val ≤ (resumed u z).val+1 ∧ (u.center.frozen.val ≠ 0 → pause ≤ (resumed u z).val) :=
  ⟨next_pause u z,fun b => (bypass u z (fun k => b k.1)).2⟩

/-- If a decreasing sign was observed in the last upper period,
either it is still set or the forward timer is not due. -/
theorem clear_interval (p : IntervalChecks M h x a (↑(a+N:ℕ))) (d : discrete h)
    (q : (H:Time) < 2*M.P.lower) (z : Watch h x a N y w)
    (b : u ≤ N) (due : (w u).val = 1) (freed : (y u).frozen.val = 0) :
    recentlyFree (hadMark y) u H := by
  rintro r lr l neg
  have first : ∃ i, r ≤ i ∧ i < u ∧ visit h x a i := by
    by_contra! c
    suffices y u = y r by rw [this] at freed; exact neg freed
    suffices ∀ i, r ≤ i → i ≤ u → y i = y r from this _ lr le_rfl
    intro i t
    induction i,t using Nat.le_induction with
    | base => intro; rfl
    | succ i t ih => intro v; exact (z.stopped i (by omega) (c i t v)).1.trans (ih (by omega))
  let i := Nat.find first
  obtain ⟨t,v,g⟩ := (show r ≤ i ∧ i < u ∧ visit h x a i from Nat.find_spec first)
  have seen : y i = y r := by
    suffices ∀ j, r ≤ j → j ≤ i → y j = y r from this _ t le_rfl
    intro j h₀
    induction j,h₀ using Nat.le_induction with
    | base => intro; rfl
    | succ j t ih =>
      intro f
      have k : ¬visit h x a j := fun e => (show j < i from f).not_ge
        (Nat.find_min' first ⟨t,by omega,e⟩)
      exact (z.stopped _ (by omega) k).1.trans (ih (by omega))
  have init := (z.tick i (by omega) g).2 (by rwa [seen])
  have active : ∀ j, i < j → j ≤ u →
      pause ≤ (w j).val ∨ (pause ≤ (w j).val+1 ∧ ∃ k, i < k ∧ k < j ∧ visit h x a k) := by
    intro j h₀
    induction j,h₀ using Nat.le_induction with
    | base => intro; exact Or.inl init
    | succ j k ih =>
      intro e
      by_cases f : visit h x a j
      · have z₀ := (z.tick j (by omega) f).1
        rcases ih (by omega) with j₀|⟨_,m,f₀,f₁,h₁⟩
        · exact Or.inr ⟨j₀.trans z₀,j,k,lt_add_one _,f⟩
        exact (at_most_two p d q f₀ f₁ (by omega) (by omega) g h₁ f).elim
      rw [(z.stopped j (by omega) f).2]
      rcases ih (by omega) with m|⟨m,t,t₀,t₁,t₂⟩
      · exact Or.inl m
      exact Or.inr ⟨m,t,t₀,by omega,t₂⟩
  have a₀ : pause = 65 := rfl
  rcases active u v le_rfl with e|⟨e,_⟩ <;> omega

end
end Gacs.Paper.Seventeen
