module

public import Gacs.Paper.Uniform.LiveLocalTrail

/-! §18.5. The first occurrence of slice d at oriented
column x has rank 1+x-src(0)+2d after the clearing transition.
Ranks outside the moving region are used only for silence. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
open Twelve Seventeen Frontier Template Access Twenty
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t n : ℕ}


variable {Q d₀ d₁ d₂ : ℕ} {c : Copy} {w : Location}

variable {N : ℕ} {r : ℕ → ℤ → Letter}

def beat (c : Copy) (d : ℕ) (i : ℤ) : ℤ := 1+i-src c 0+2*d

theorem frontDistance (h : Direct Q c) (g : d₀ < c.length) :
    src c 0 ≤ src c d₀ + d₀ := by
  induction d₀ with
  | zero => simp
  | succ d ih =>
    have := (adjacent h g).1
    specialize ih (by omega)
    omega

theorem positive (h : Direct Q c) (g : d₀ < c.length) (w : src c d₀ ≤ i) :
    0 < beat c d₀ i := by
  have := frontDistance h g
  unfold beat
  omega

theorem small (h : Direct Q c) (g : d₀ < c.length) (w : i ≤ dst c d₀) :
    beat c d₀ i ≤ 3*(Q:ℤ) := by
  have z := endpoints h h.positive
  have e := endpoints h g
  have k := fits h
  unfold beat
  unfold axis at z e
  cases u : c.travel <;> simp [u] at z e <;> omega

structure Pattern (c : Copy) (t : ℕ) (z : ℤ → Letter) : Prop where
  early : ∀ i, t < beat c 0 i → z i = none
  before : ∀ d, d < c.length → ∀ i, i < src c d →
    ((t:ℤ) = beat c d i ∨ (t:ℤ) = beat c d i + 1) → z i = none
  first : ∀ d, d < c.length → ∀ i, src c d ≤ i → i ≤ dst c d →
    (t:ℤ) = beat c d i → z i = some (mark c d)
  second : ∀ d, d < c.length → ∀ i, src c d ≤ i → i ≤ dst c d →
    (t:ℤ) = beat c d i + 1 → Trail c d i (z i) (z (i+1))

namespace Run
variable (h : Run Q N c r)
include h

theorem start : Pattern c 0 (r 0) := by
  refine ⟨fun i _ => h.initial _,fun d _ i _ _ => h.initial _,?_,?_⟩
  · intro d g i a _ u
    have := positive h.direct g a;omega
  intro d g i a _ u
  have := positive h.direct g a;omega

variable (b : t < N) (k : Pattern c t (r t))
include b k

theorem aheadSilent (e : (↑(t+1):ℤ) < beat c 0 i) : r (t+1) i = none := by
  by_cases j : here Q c i
  · rw [h.day _ b _ j,k.early i (by unfold beat at *;omega),
      k.early (i-1) (by unfold beat at *;omega),k.early (i+1) (by unfold beat at *;omega)]
    exact blank h.direct j _ (by unfold beat at *;omega) (by simp)
  exact h.outside _ _ j

theorem silent (g : d₀ < c.length) (off : i < src c d₀)
    (e : (↑(t+1):ℤ) = beat c d₀ i ∨ (↑(t+1):ℤ) = beat c d₀ i + 1) :
    r (t+1) i = none := by
  by_cases j : here Q c i
  · have old : r t i = none := by
      rcases e with a|a
      · cases d₀ with
        | zero => exact k.early _ (by omega)
        | succ d =>
          have w := adjacent h.direct g
          exact k.before d (by omega) i (by omega) (Or.inr (by unfold beat at *;omega))
      exact k.before _ g _ off (Or.inl (by omega))
    have back := k.before _ g (i-1) (by omega) (by unfold beat at *;omega)
    have notFirst : i ≠ src c 0 := (off.trans_le (frontOrder h.direct g)).ne
    rw [h.day _ b _ j,old,back]
    apply blank h.direct j _ notFirst
    cases d₀ with
    | zero =>
      rw [k.early (i+1) (by unfold beat at *;omega)]
      simp
    | succ d =>
      have a := adjacent h.direct g
      have p : (t:ℤ) = beat c d (i+1) ∨ (t:ℤ) = beat c d (i+1)+1 := by unfold beat at *;omega
      by_cases z : i+1 < src c d
      · rw [k.before d (by omega) _ z p]
        simp
      have y := goes h.direct (by omega : d < c.length)
      have w : r t (i+1) = some (mark c d) := by
        rcases p with u|u
        · exact k.first d (by omega) _ (by omega) (by omega) u
        exact (k.second d (by omega) _ (by omega) (by omega) u).2.1 (by omega)
      rw [w]
      exact noEarly h.direct g off (by omega) _
  exact h.outside _ _ j

end Run
end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy

