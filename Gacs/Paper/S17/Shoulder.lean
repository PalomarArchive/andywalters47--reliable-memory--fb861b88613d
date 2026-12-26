module

public import Gacs.Paper.S17.Ripple

/-! Lemma 17.2 part 4 supplies protected runs to §20. The age
correction is performed on the service calls at each position, in
arbitrary order or simultaneously. Each service block costs one
maximal inter-switch interval. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

structure Bank where
  d : ℕ
  row : ℕ → ℕ → ℤ
  serves : ℕ → ℕ → Bool
  first : slope (row 0) d

structure Plays (b : Bank) (T N : ℕ) : Prop where
  localStep : ∀ t, t < N → ∀ i, i ≤ b.d →
    b.row (t+1) i = ripple (b.row t) b.d (b.serves t) i
  visits : ∀ t, t+T ≤ N → ∀ i, i < b.d → ∃ u, t ≤ u ∧ u < t+T ∧ b.serves u i = true

variable {b : Bank} {T N t u i : ℕ}

/-- All interior links are preserved during a correction and the last
cell remains at its old age. -/
theorem shape (h : Plays b T N) (w : t ≤ N) :
    slope (b.row t) b.d ∧ b.row t b.d = b.row 0 b.d := by
  induction t with
  | zero => exact ⟨b.first,rfl⟩
  | succ t ih =>
    obtain ⟨f,g⟩ := ih (by omega)
    constructor
    · intro i p
      rw [h.localStep t w (i+1) p,h.localStep t w i p.le]
      exact holds f i p
    · rw [h.localStep t w b.d le_rfl,(bound _ _ _ _).2.2 le_rfl,g]

/-- Signed heights never decrease throughout an unresolved repair. -/
theorem rises (h : Plays b T N) (w : u ≤ N) (a : t ≤ u) (k : i ≤ b.d) :
    b.row t i ≤ b.row u i := by
  induction u, a using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [h.localStep n w i k]
    exact le_trans (ih (by omega)) (bound _ _ _ _).1

def target (b : Bank) (i : ℕ) := b.row 0 b.d + b.d - (i:ℤ)

/-- In one interval offering service to each site, the lower bound
on all heights rises by one unit up to the slope cap. -/
theorem lift_floor (h : Plays b T N) (a : ℤ) (w : t+T ≤ N)
    (f : ∀ j, j ≤ b.d → min a (target b j) ≤ b.row t j)
    (k : i ≤ b.d) :
    min (a+1) (target b i) ≤ b.row (t+T) i := by
  have r := f i k
  have p := rises h w (show t ≤ t+T by omega) k
  by_cases l : i = b.d
  · have g := (shape h w).2
    unfold target
    subst i
    omega
  by_cases m : target b i ≤ a
  · omega
  obtain ⟨u,v,e,y⟩ := h.visits t w i (by omega)
  have g : ∀ j, j ≤ b.d → min a (target b j) ≤ b.row u j :=
    fun j q => le_trans (f j q) (rises h (by omega) v q)
  have j := rises h w e.le k
  by_cases z : b.row u i ≤ a
  · have x := rises h w (show u+1 ≤ t+T by omega) k
    have hh := level_step (shape h (by omega : u ≤ N)).1 a
      (b.row 0 b.d + b.d) g (show i < b.d by omega) (lt_of_not_ge m) z y
    rw [h.localStep u (by omega) i k,hh] at x
    have q := g i k
    omega
  omega

/-- After two inter-switch intervals per link the near cell reaches
the maximal height the fixed far end permits, unless contact has
already ended the correction. -/
theorem endpoint (h : Plays b T N) (w : 2*b.d*T ≤ N) :
    b.row 0 b.d + (b.d:ℤ) ≤ b.row N 0 := by
  have step : ∀ n : ℕ, n*T ≤ N → ∀ i : ℕ, i ≤ b.d →
      min (b.row 0 b.d - b.d + n) (target b i) ≤ b.row (n*T) i := by
    intro n
    induction n with
    | zero =>
      intro _ i k
      simp only [zero_mul,Nat.cast_zero,add_zero]
      exact le_trans (min_le_left _ _) (floor_height b.first k)
    | succ n ih =>
      intro e i k
      rw [Nat.succ_mul] at e ⊢
      rw [Nat.cast_succ,← add_assoc]
      exact lift_floor h _ e (ih (by omega)) k
  have q := step (2*b.d) w 0 (Nat.zero_le _)
  have r := rises h (le_refl N) w (Nat.zero_le b.d)
  unfold target at q
  omega

end
end Gacs.Paper.Seventeen
