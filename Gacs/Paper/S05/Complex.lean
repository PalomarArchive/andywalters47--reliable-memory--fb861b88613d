module

public import Gacs.Paper.S05.Segments

/-! Gács Definitions 5.3 and 5.8, pp. 41–44. A
centrally aggregating complex specifies the entire symbol
of child 1 from its field. No extra condition that γ is a
section of that field is needed. -/

@[expose] public section

namespace Gacs.Paper
open Gacs.Strong (Word Field read)
noncomputable section

variable {q r d Q : ℕ} {F : Field q d} {G : Field r (Q*d)}
    {φ : BlockCode (Word q) (Word r) Q} {a : Fin Q} {γ : Word d → Word q}

/-- A binary field attains every bit vector of its declared
length, because its positions are injective. -/
theorem read_surjective (F : Field q d) : Function.Surjective (read F) :=
  F.ordered.injective.surjective_comp_right

/-- Splitting the parent field of an actual codeword gives
the child field at every address. -/
theorem read_child (ag : aggregates φ F G) (u : Word r) (i : Fin Q) :
    read F (φ.encode u i) = splitWord (read G u) i := by
  rw [aggregate_codeword ag,split_concat]

/-- Every field value is realizable at a prescribed child
of a codeword. Consequently reading the controlling field
of γ(b) always gives b. -/
theorem read_control (c : controls φ F G a γ) (b : Word d) : read F (γ b) = b := by
  obtain ⟨u,e⟩ := read_surjective G (concat (fun _ : Fin Q => b))
  have h : read F (φ.encode u a) = b := by
    rw [read_child c.1,e,split_concat]
  have ctrl := c.2 u
  rw [h] at ctrl
  rw [← ctrl,h]

abbrev Letters (cap : ℕ → ℕ) := fun k => Word (cap k)

structure CodeComplex {cap : ℕ → ℕ} (H : Hierarchy (Letters cap)) (d : ℕ) where
  F : ∀ k, Field (cap k) (trackSize H d k)
  γ : ∀ k, Word (trackSize H d k) → Word (cap k)
  control : ∀ k, controls (H.φ k) (F k) (F (k+1)) (second H k) (γ k)

variable {cap : ℕ → ℕ} {H : Hierarchy (Letters cap)} (C : CodeComplex H d)
    (ρ : ℤ → Word d)

def selectedStates (k : ℕ) := C.γ k (payload H ρ k 0)

/-- In the states chosen in Definition 5.8, every central
field is precisely the requested source segment. -/
theorem selected_field (k : ℕ) :
    read (C.F k) (selectedStates C ρ k) = payload H ρ k 0 :=
  read_control (C.control k) _

/-- If a parent field is the correct input segment then
each child field is the subsegment at that address. -/
theorem payload_child (k : ℕ) (p : ℤ) (u : Word (cap (k+1)))
    (h : read (C.F (k+1)) u = payload H ρ (k+1) p) (i : Fin (H.Q k)) :
    read (C.F k) ((H.φ k).encode u i) = payload H ρ k (coordinate H k p i) := by
  refine (read_child (C.control k).1 u i).trans ?_
  have a : (read (C.F (k+1)) u : Word (H.Q k * trackSize H d k)) =
      concat (fun b : Fin (H.Q k) => payload H ρ k (coordinate H k p b)) := h
  exact (congrArg (fun z : Word (H.Q k * trackSize H d k) => splitWord z i) a).trans
    (congrFun (split_concat _) i)

/-- The prescribed central symbols are fitted in the sense
of (5.4). The verification uses address 1 exactly. -/
theorem selected_fitted : fitted H (selectedStates C ρ) := by
  intro k
  have h := payload_child C ρ k 0 _ (selected_field C ρ (k+1)) (second H k)
  have z : coordinate H k 0 (second H k) = 0 := by simp [coordinate,second]
  rw [z] at h
  rw [(C.control k).2 _,h]
  rfl

/-- The field of every lattice cell at every level is the
corresponding contiguous input segment, including away from
the centers. -/
theorem limit_field : ∀ k z,
    read (C.F k) (limitRow H (selectedStates C ρ) k z) = payload H ρ k z := by
  refine from_centers H (fun k z =>
    read (C.F k) (limitRow H (selectedStates C ρ) k z) = payload H ρ k z)
    (selected_field C ρ) ?_
  intro k p i h
  rw [limit_writes (selected_fitted C ρ) k p i]
  exact payload_child C ρ k p _ h i

def encodeInfinite (v : ∀ k, Vacancy (Letters cap k)) :=
  preparedRows H v (selectedStates C ρ) 0

/-- The bottom row of the infinite encoding has the original
input at every site in the distinguished track. -/
theorem initial_field (v : ∀ k, Vacancy (Letters cap k)) (x : ℤ) :
    read (C.F 0) (encodeInfinite C ρ v x) = ρ x := by
  have h := expand_place H v (limitRow H (selectedStates C ρ)) 0 x
  have e : place H 0 x = x := by simp [place,anchor,size]
  rw [e] at h
  unfold encodeInfinite preparedRows
  rw [h,limit_field,payload_bottom]

/-- Definition 5.8 gives a code configuration when the
configuration-code and occupancy checks of the preceding
proposition hold. These checks remain visible. -/
theorem encoded_hierarchical {v : ∀ k, Vacancy (Letters cap k)}
    (codes : configurationCodes H v) (live : ∀ k, occupied (v k) (selectedStates C ρ k))
    (children : preservesCells H v) : hierarchical H v (encoder H v) (encodeInfinite C ρ v) :=
  rows_hierarchical codes (limit_writes (selected_fitted C ρ))
    (full_limit (selected_fitted C ρ) live children)

end
end Gacs.Paper
