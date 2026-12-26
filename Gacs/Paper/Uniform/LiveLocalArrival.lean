module

public import Gacs.Paper.Uniform.LiveLocalRank

/-! §18.5. Induction on real leg advances. At each first
occurrence the true old stamp either triggers a post or clears
the way for the slice arriving from immediately behind. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
open Twelve Seventeen Frontier Template Access Twenty
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t n : ℕ}


variable {Q d₀ d₁ d₂ : ℕ} {c : Copy} {w : Location}

variable {N : ℕ} {r : ℕ → ℤ → Letter}

namespace Run
variable (h : Run Q N c r) (b : t < N) (k : Pattern c t (r t))
include h b k

theorem arrives (g : d₀ < c.length) (a : src c d₀ ≤ i) (f : i ≤ dst c d₀)
    (e : (↑(t+1):ℤ) = beat c d₀ i) : r (t+1) i = some (mark c d₀) := by
  have j := between h.direct g a f
  rw [h.day _ b _ j]
  have fromBack (go : src c d₀ < i) : r t (i-1) = some (mark c d₀) :=
    k.first _ g _ (by omega) (by omega) (by unfold beat at *;omega)
  cases d₀ with
  | zero =>
    rw [k.early i (by omega)]
    rcases a.eq_or_lt with z|z
    · rw [← z];exact launch h.direct _ _
    rw [fromBack z,k.early (i+1) (by unfold beat at *;omega)]
    exact firstMove h.direct j z f
  | succ d =>
    have g₀ : d < c.length := by omega
    have w := adjacent h.direct g
    have atOld : (t:ℤ) = beat c d i+1 := by unfold beat at *;omega
    have atHead : (t:ℤ) = beat c d (i+1) := by unfold beat at *;omega
    have prior (e : i < dst c d) : r t (i+1) = some (mark c d) :=
      k.first d g₀ _ (by omega) (by omega) atHead
    rcases a.eq_or_lt with z|z
    · have u := goes h.direct g
      rw [prior (by omega)]
      rcases (changes h.direct g) with ⟨q,_⟩|⟨q,_⟩
      · have old := (k.second d g₀ i (by omega) (by omega) atOld).2.1 (by omega)
        rw [old,← z]
        exact sameColumn h.direct g q _
      rw [k.before d g₀ i (by omega) (Or.inr atOld),← z]
      exact newColumn h.direct g q _
    rw [fromBack z]
    have prev := k.second d g₀ i (by omega) (by omega) atOld
    by_cases jump : i < dst c d
    · rw [prev.2.1 jump,prior jump]
      exact nextMove h.direct j g z f
    have same : dst c (d+1) = dst c d := by omega
    apply terminal h.direct j g f (by omega)
    rcases prev.1 with u|u
    · exact Or.inl u
    exact Or.inr ⟨u,prev.2.2 (by omega) (repeated h.direct g same) u⟩

theorem follows (g : d₀ < c.length) (a : src c d₀ ≤ i) (f : i ≤ dst c d₀)
    (e : (↑(t+1):ℤ) = beat c d₀ i + 1) :
    Trail c d₀ i (r (t+1) i) (r (t+1) (i+1)) := by
  have j := between h.direct g a f
  have z := k.first _ g _ a f (by omega)
  rcases f.eq_or_lt with q|q
  · have y := goes h.direct g
    have u := (k.second _ g (i-1) (by omega) (by omega)
      (by unfold beat at *;omega)).2.1 (by omega)
    exact lastTrail h g j q b z u
  have live : r (t+1) i = some (mark c d₀) := by
    rw [h.day _ b _ j,z]
    have skip (u : r t (i+1) = none) :
        nextStamp c i (some (mark c d₀)) (r t (i-1)) (r t (i+1)) = some (mark c d₀) := by
      rw [u]
      exact holdNext j q _ _ (by simp) rfl
    cases d₀ with
    | zero => exact skip (k.early (i+1) (by unfold beat at *;omega))
    | succ d =>
      have w := adjacent h.direct g
      have prev := k.second d (by omega) (i+1) (by omega) (by omega)
        (by unfold beat at *;omega)
      rcases prev.1 with u|u
      · exact skip u
      rw [u]
      apply holdNext j q _ _ _ (stamps h.direct g).1
      intro eq
      have := unique h.direct g (by omega) (Option.some.inj eq)
      omega
  exact ⟨Or.inr live,fun _ => live,fun w => (q.ne w).elim⟩

theorem advance : Pattern c (t+1) (r (t+1)) :=
  ⟨fun _ a => h.aheadSilent b k a,fun _ e _ w q => h.silent b k e w q,
    fun _ e _ w q r => h.arrives b k e w q r,
    fun _ e _ w q r => h.follows b k e w q r⟩

omit b k in
theorem pattern (b : t ≤ N) : Pattern c t (r t) := by
  induction t with
  | zero => exact h.start
  | succ t ih => exact h.advance b (ih (by omega))

end Run
end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy

