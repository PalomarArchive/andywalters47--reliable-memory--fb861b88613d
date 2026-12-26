module

public import Gacs.Paper.S05.Encoding

/-! Gács Proposition 5.7 and the subsequent decoding
statement, pp. 43–44. An occupied fitted sequence and
occupied children give coverage. The separate condition of
being a configuration code (Definition 5.3) is used only
to identify higher rows by sliding decoding. -/

@[expose] public section

namespace Gacs.Paper
noncomputable section

variable {T : ℕ → Type} {H : Hierarchy T} {v : ∀ k, Vacancy (T k)}
    {s : ∀ k, T k} {w : LatticeRows T}

/-- A property true at all centers and passed from parents
to children holds everywhere. Each site's ancestry reaches
a center after finitely many levels. -/
theorem from_centers (H : Hierarchy T) (P : ℕ → ℤ → Prop)
    (center : ∀ k, P k 0)
    (step : ∀ k p (i : Fin (H.Q k)), P (k+1) p → P k (coordinate H k p i)) :
    ∀ k z, P k z := by
  suffices aux : ∀ n k z, Int.natAbs z ≤ n → P k z from fun k z => aux _ k z le_rfl
  intro n
  induction n with
  | zero =>
    intro k z e
    rw [show z = 0 by omega]
    exact center k
  | succ n ih =>
    intro k z e
    by_cases zero : z = 0
    · exact zero.symm ▸ center k
    have dec := parent_contracts H k zero
    have s := step k (parent H k z) (address H k z) (ih _ _ (by omega))
    rwa [coordinate_parent] at s

def preservesCells (H : Hierarchy T) (v : ∀ k, Vacancy (T k)) :=
  ∀ k u, occupied (v (k+1)) u → ∀ i, occupied (v k) ((H.φ k).encode u i)

/-- The stated local occupancy check and occupied centers
ensure the limit rows have no missing cells on their grids. -/
theorem full_limit (fit : fitted H s) (live : ∀ k, occupied (v k) (s k))
    (children : preservesCells H v) : full v (limitRow H s) := by
  apply from_centers H (fun k z => occupied (v k) (limitRow H s k z)) live
  intro k p i on
  rw [limit_writes fit k p i]
  exact children k _ on i

def preparedRows (H : Hierarchy T) (v : ∀ k, Vacancy (T k)) (s : ∀ k, T k) :=
  expand H v (limitRow H s)

/-- Proposition 5.7 on ℤ in the nonvacant case used in
Lemma 5.12(c). For the actual configuration encoder every
upper row maps to its predecessor. The chosen values are
realized, and the bodies cover the line without overlap. -/
theorem proposition57 (fit : fitted H s) (live : ∀ k, occupied (v k) (s k))
    (children : preservesCells H v) (k : ℕ) :
    encoder H v k (preparedRows H v s (k+1)) = preparedRows H v s k ∧
    preparedRows H v s k (anchor H k) = s k ∧
    separated (v k) (size H k) (preparedRows H v s k) ∧
    coversLine (v k) (size H k) (preparedRows H v s k) := by
  have on := full_limit fit live children
  exact ⟨encode_expansion (limit_writes fit) on k,expand_anchor H v s k,
    expand_separated H v _ k,expand_covers H on k⟩

def configurationCodes (H : Hierarchy T) (v : ∀ k, Vacancy (T k)) :=
  ∀ k a, separated (v (k+1)) (size H (k+1)) a → canonicalGaps (v (k+1)) a →
    decodeConfig (H.φ k) (v (k+1)) (size H k) (encoder H v k a) = a

/-- One explicit sufficient check for the configuration
code condition in 5.3 is disjoint acceptance and a nonblank
first letter in every accepted word. -/
theorem codes_of_markers
    (free : ∀ k, overlapFree (H.φ k) (v (k+1)))
    (mark : ∀ k z, accepted (H.φ k) (v (k+1)) z →
      z ⟨0,lt_trans (by decide) (H.interior k)⟩ ≠ (v k).vac) :
    configurationCodes H v := by
  intro k a sep gaps
  exact marked_roundtrip _ (free k) (mark k) (encode_emits _ _ (size_pos H k) sep)
    (encode_fill _ _ _ _ _) sep gaps

/-- Finite iteration of the actual sliding decoder (5.2)
recovers the constructed upper rows if the block codes are
configuration codes, as stipulated by Definition 5.3. -/
theorem decode_rows (codes : configurationCodes H v)
    (e : writes H w) (on : full v w) (k : ℕ) :
    higher H v (expand H v w 0) k = expand H v w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [higher,ih,← encode_expansion e on k]
    exact codes k _ (expand_separated H v w (k+1)) (expand_gaps H on (k+1))

/-- All tests of Definitions 4.18 and 5.4 hold for these
rows with full occupancy and genuine configuration codes. -/
theorem rows_hierarchical (codes : configurationCodes H v)
    (e : writes H w) (on : full v w) :
    hierarchical H v (encoder H v) (expand H v w 0) := by
  intro k
  change encoder H v k (higher H v (expand H v w 0) (k+1)) = higher H v (expand H v w 0) k ∧
    coversLine (v (k+1)) (size H (k+1)) (higher H v (expand H v w 0) (k+1))
  rw [decode_rows codes e on,decode_rows codes e on]
  exact ⟨encode_expansion e on k,expand_covers H on (k+1)⟩

end
end Gacs.Paper
