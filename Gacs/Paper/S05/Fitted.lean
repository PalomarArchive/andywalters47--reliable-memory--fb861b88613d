module

public import Gacs.Paper.S05.Coordinates

/-! Gács, Proposition 5.7, pp. 43–44 on ℤ. First carry
out (5.5) through (5.8) on the shifted lattices. At the
top choose arbitrary states, fixing the center. The proof
of stabilization is independent of every other choice. -/

@[expose] public section

namespace Gacs.Paper
noncomputable section

variable {T : ℕ → Type} (H : Hierarchy T)

abbrev LatticeRows (S : ℕ → Type) := ∀ k, ℤ → S k

def partialRow (w : LatticeRows T) : ℕ → LatticeRows T
  | 0 => w
  | h+1 => fun k z =>
    (H.φ k).encode (partialRow w h (k+1) (parent H k z)) (address H k z)

def centered (w : LatticeRows T) (s : ∀ k, T k) := ∀ k, w k 0 = s k

def writes (w : LatticeRows T) := ∀ k p (i : Fin (H.Q k)),
  w k (coordinate H k p i) = (H.φ k).encode (w (k+1) p) i

variable {H} {s : ∀ k, T k} {w v : LatticeRows T}

/-- Equation (5.8) iterated downwards. Every finite
encoding with the prescribed top center agrees at the
center of the resulting row. -/
theorem partial_center (fit : fitted H s) (init : centered w s) (h : ℕ) :
    centered (partialRow H w h) s := by
  induction h with
  | zero => exact init
  | succ h ih =>
    intro k
    simp only [partialRow,(center_parent H k).1,(center_parent H k).2,ih (k+1),fit k]

/-- The partial encodings of (5.7) agree at any index z
once both depths reach its absolute value. The top rows
may differ arbitrarily outside the chosen centers. -/
theorem stabilized (fit : fitted H s) (left : centered w s) (right : centered v s)
    (n k h g : ℕ) (z : ℤ) (bound : z.natAbs ≤ n) (l : n ≤ h) (r : n ≤ g) :
    partialRow H w h k z = partialRow H v g k z := by
  induction n generalizing k h g z with
  | zero =>
    have ez : z = 0 := by omega
    rw [ez,partial_center fit left,partial_center fit right]
  | succ n ih =>
    by_cases ez : z = 0
    · rw [ez,partial_center fit left,partial_center fit right]
    obtain _|h := h
    · omega
    obtain _|g := g
    · omega
    have decrease := parent_contracts H k ez
    simp only [partialRow,ih (k+1) h g (parent H k z) (by omega) (by omega) (by omega)]

variable (H s)

def defaultRow : LatticeRows T := fun k _ => s k

def limitRow : LatticeRows T := fun k z =>
  partialRow H (defaultRow s) z.natAbs k z

variable {H s}

/-- The chosen limit reads the prescribed state at each
center, starting with the origin at level one. -/
theorem limit_center (H : Hierarchy T) (s : ∀ k, T k) :
    centered (limitRow H s) s := fun _ => rfl

/-- The limit is the eventual value of every sequence
of finite encodings allowed by (5.5) on ℤ. -/
theorem limit_eventual (fit : fitted H s) (init : centered w s)
    (k : ℕ) (z : ℤ) {h : ℕ} (depth : z.natAbs ≤ h) :
    limitRow H s k z = partialRow H w h k z :=
  stabilized fit (w := defaultRow s) (fun _ => rfl) init z.natAbs k _ _ z
    le_rfl le_rfl depth

/-- The limit respects the original block code at every
address of every upper cell. No infinite decoding occurs. -/
theorem limit_writes (fit : fitted H s) : writes H (limitRow H s) := by
  intro k p i
  let z := coordinate H k p i
  let h := z.natAbs + p.natAbs
  have init : centered (defaultRow s) s := fun _ => rfl
  have lhs := limit_eventual fit init k z (h := h+1) (by unfold h; omega)
  have rhs := limit_eventual fit init (k+1) p (h := h) (by unfold h; omega)
  unfold z at lhs
  simp only [partialRow,(parent_coordinate H k p i).1,(parent_coordinate H k p i).2] at lhs
  rw [lhs,rhs]

/-- Proposition 5.7 at the bases xₖ + z Bₖ. A fitted
sequence determines a system of compatible rows with its
specified states at xₖ. -/
theorem fitted_rows (fit : fitted H s) :
    ∃ w : LatticeRows T, writes H w ∧ centered w s :=
  ⟨limitRow H s,limit_writes fit,limit_center H s⟩

end
end Gacs.Paper
