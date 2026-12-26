module

public import Gacs.Paper.Uniform.LiveLocalArrival

/-! §18.5. In both directions every scheduled slice occurs
at its true old destination within three Q ticks after the
clearing step. The next tick that reads it is still in the leg. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
open Twelve Seventeen Frontier Template Access Twenty
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t n : ℕ}


variable {Q d₀ d₁ d₂ : ℕ} {c : Copy} {w : Location}

variable {N : ℕ} {r : ℕ → ℤ → Letter}

def hit (c : Copy) (d : ℕ) := (beat c d (dst c d)).toNat

theorem timing (h : Direct Q c) (g : d₀ < c.length) :
    0 < hit c d₀ ∧ hit c d₀ ≤ 3*Q := by
  have z : 0 < beat c d₀ (dst c d₀) := positive h g (goes h g).le
  have a := small h g le_rfl
  unfold hit;omega

theorem arrival {root : Turn.seat s.next x = 0} {y : Wave.Triple s}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (a : Direct s.next.Q c) (b : Schedule v y n N c)
    (time : 3*s.next.Q+1 ≤ N) (g : d₀ < c.length) :
    1+hit c d₀ ≤ N ∧
    stream v d x (n+1+hit c d₀) c (mark c d₀).target = some (mark c d₀) := by
  have w := timing a g
  have f := (evolution h reads a b).pattern (show hit c d₀ ≤ N by omega)
  have z := f.first _ g (dst c d₀) (goes a g).le le_rfl
    (Int.toNat_of_nonneg (positive a g (goes a g).le).le)
  unfold routeLine dst at z
  rw [axis_twice] at z
  exact ⟨by omega,z⟩

theorem priced (a : Direct Q c) : 3*Q+1 ≤ 10*Q-1 := by
  have := fits a
  have := a.positive
  omega

end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy

