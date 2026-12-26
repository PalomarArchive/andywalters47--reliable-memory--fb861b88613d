module

public import Gacs.Paper.S17.Recent

/-! Lemma 17.2(4) into §20.2. One endpoint can still have an
old, pre-contact Heal-sync pending when the first legal edge
appears. Keep that read, the two old signs and both timers.
No agreeing or simultaneous read at the meeting is assumed. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {x y : ℕ → ℤ} {X Y F G : ℕ → Prop} {k t u i j v L n : ℕ}

def since (x : ℕ → ℤ) (k i : ℕ) := x (k+1+i)

structure Residual (x : ℕ → ℤ) (X : ℕ → Prop) (k t L : ℕ) : Prop where
  fixed : x (k+1) = x k
  short : t ≤ k+L
  plus : 0 < motion x t → ∀ i, k ≤ i → i ≤ t → ¬X i
  minus : motion x t < 0 → ∀ i, k ≤ i → i ≤ t → X i

def permitAt (x : ℕ → ℤ) (X Y F : ℕ → Prop) (k u t L : ℕ) :=
  (u ≤ k ∧ Residual x X k t L) ∨
  (k < u ∧ Permission X Y u t L (motion x t) ∧
    (0 < motion x t → ¬Y u ∨ recentlyFree F u L))

/-- An old positive correction forbids a new negative one. An
old negative correction forbids a positive correction by the
sign test and a positive March or Finish by the timer. Two old
corrections still pending would preclude the first contact. -/
theorem split_sign (a : permitAt x X Y F k u i L) (b : permitAt y Y X G k v j L)
    (r : u ≤ j) (s : v ≤ i) (e : F k)
    (m : ¬linked (x k) (y k)) (p : linked (x (k+1)) (y (k+1)))
    (f : 0 < motion x i) (g : motion y j < 0) : False := by
  rcases a with ⟨_,a⟩|⟨z,a,q⟩ <;> rcases b with ⟨_,b⟩|⟨c,b,_⟩
  · rw [a.fixed,b.fixed] at p
    exact m p
  · exact a.plus f v c.le s (b.minus g).2
  · rcases q f with h|h
    · exact h (b.minus g u z.le r)
    exact h k z.le (r.trans b.short) e
  exact not_opposite a b s r f g

/-- This prohibits either order of two overlapping adverse writes
across the first legal seam. -/
theorem same_at_join (a : permitAt x X Y F k u i L) (b : permitAt y Y X G k v j L)
    (r : u ≤ j) (s : v ≤ i) (e : F k) (d : G k)
    (m : ¬linked (x k) (y k)) (p : linked (x (k+1)) (y (k+1))) :
    sameSign (motion x i) (motion y j) := by
  have b₀ := split_sign a b r s e m p
  have a₀ := split_sign b a s r d (fun w => m (reverse_link w)) (reverse_link p)
  unfold sameSign
  by_cases h : 0 < motion x i
  · exact Or.inl ⟨h.le,le_of_not_gt (b₀ h)⟩
  by_cases f : 0 < motion y j
  · exact Or.inl ⟨le_of_not_gt (a₀ f),f.le⟩
  omega

structure Gate (x y : ℕ → ℤ) (X Y F : ℕ → Prop) (k n L : ℕ) : Prop where
  marked : F k
  before : ¬linked (x k) (y k)
  met : linked (x (k+1)) (y (k+1))
  writes : ∀ t, k < t → t < n → x (t+1) ≠ x t →
    ∃ u, u ≤ t ∧ (∀ i, u ≤ i → i ≤ t → x i = x t) ∧
    (linked (x (max (k+1) u)) (y (max (k+1) u)) →
      linked (x (t+1)) (y (max (k+1) u)) ∧ permitAt x X Y F k u t L)

/-- The ordinary overlapping-read proof can now start at the
first legal edge, including each genuinely unfinished old read. -/
theorem restrict_gate (a : Gate x y X Y F k n L) (b : Gate y x Y X G k n L) :
    isolatedRead (since x k) (since y k) (n-(k+1)) := by
  intro t p w h
  unfold since at h w ⊢
  obtain ⟨u,d,f,g⟩ := a.writes (k+1+t) (by omega) (by omega) h
  let c := u-(k+1)
  have z : c ≤ t := by unfold c; omega
  have e : k+1+c = max (k+1) u := by unfold c; omega
  have m := w c z
  rw [e] at m
  obtain ⟨l,r⟩ := g m
  refine ⟨c,z,fun i j q => f _ (by unfold c at j; omega) (by omega),
    fun _ => by rw [e]; exact l,?_⟩
  intro i j q
  change sameSign (motion x (k+1+t)) (motion y (k+1+i))
  by_cases y₀ : y (k+1+i+1) = y (k+1+i)
  · unfold sameSign motion; omega
  obtain ⟨v,x₀,_,a₀⟩ := b.writes (k+1+i) (by omega) (by omega) y₀
  have h₁ := w (v-(k+1)) (by omega)
  rw [show k+1+(v-(k+1)) = max (k+1) v by omega] at h₁
  exact same_at_join r (a₀ (reverse_link h₁)).2 (by unfold c at j; omega)
    (by omega) a.marked b.marked a.before a.met

/-- The seam remains a legal height edge at every later date
up to the recovery deadline. -/
theorem after_meeting (a : Gate x y X Y F k n L) (b : Gate y x Y X G k n L)
    (t : ℕ) (l : k < t) (m : t ≤ n) : linked (x t) (y t) := by
  have h := glued (x := since x k) (y := since y k) a.met
    (restrict_gate a b) (restrict_gate b a) (t-(k+1)) (by omega)
  unfold since at h
  rwa [show k+1+(t-(k+1)) = t by omega] at h

end
end Gacs.Paper.Seventeen
