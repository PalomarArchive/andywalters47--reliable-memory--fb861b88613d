module

public import Gacs.Paper.S02.Deterministic
public import Mathlib.Data.Finset.Sort

/-! Gács, math/0003117v2, §2.2, pp. 14–15. The alphabet and
ordered projections here are exactly those of the reviewed
statement. A field can equivalently be given by a nonempty
subset of bit positions. -/

@[expose] public section

namespace Gacs.Paper
open Gacs.Strong (Word Field read)
noncomputable section

variable {X S : Type} {q d e : ℕ}

/-- Definition 2.5. A local state of capacity q is a binary
string with exactly 2 to the q possible values. -/
theorem capacity (q : ℕ) : Fintype.card (Word q) = 2^q := by simp [Word]

def positions (F : Field q d) := Finset.univ.image F.pos
def fieldOf (A : Finset (Fin q)) (h : A.Nonempty) : Field q A.card where
  nonempty := Finset.card_pos.mpr h
  pos := A.orderEmbOfFin rfl
  ordered := (A.orderEmbOfFin rfl).strictMono

/-- The set of positions of an ordered field is nonempty and
has precisely the width declared in its type. -/
theorem width (F : Field q d) : (positions F).Nonempty ∧ (positions F).card = d := by
  have h : (positions F).card = d := by
    rw [positions,Finset.card_image_of_injective _ F.ordered.injective]
    simp
  exact ⟨Finset.card_pos.mp (h.symm ▸ F.nonempty),h⟩

/-- Every nonempty finite subset of bit positions defines
a field with exactly that set of positions. -/
theorem positions_fieldOf (A : Finset (Fin q)) (h : A.Nonempty) :
    positions (fieldOf A h) = A := by
  apply Finset.coe_injective
  simp only [positions,fieldOf,Finset.coe_image,Finset.coe_univ,Set.image_univ,
    Finset.range_orderEmbOfFin]

/-- The chosen order in the reviewed statement is forced by
the increasing enumeration in Definition 2.6. -/
theorem prescribed (F : Field q d) :
    F.pos = (positions F).orderEmbOfFin (width F).2 :=
  Finset.orderEmbOfFin_unique (width F).2
    (fun j => Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩) F.ordered

/-- No field exceeds the capacity of its own local alphabet. -/
theorem fits (F : Field q d) : d ≤ q := by
  have h := Finset.card_le_univ (positions F)
  simpa only [(width F).2,Fintype.card_fin] using h

def relativeWidth (_F : Field q d) : ℝ := (d : ℝ) / q

def all (q : ℕ) (h : 0 < q) : Field q q := ⟨h,id,strictMono_id⟩

/-- Reading the field called All returns the state itself. -/
theorem read_all (a : Word q) (h : 0 < q) : read (all q h) a = a := rfl

def interval (q i j : ℕ) (h : i < j) (bound : j ≤ q) : Field q (j-i) where
  nonempty := by omega
  pos k := ⟨i+k.val,by omega⟩
  ordered := by
    intro a b lt
    exact Nat.add_lt_add_left lt i

/-- The interval in (2.7) reads precisely the bits from i
inclusive to j exclusive. -/
theorem interval_read (a : Word q) {i j : ℕ} (h : i < j) (bound : j ≤ q)
    (k : Fin (j-i)) :
    read (interval q i j h bound) a k = a ⟨i+k.val,by omega⟩ := rfl

def track (F : Field q d) (a : Config X (Word q)) : Config X (Word d) :=
  fun x => read F (a x)

def subfield (F : Field q d) (G : Field d e) : Field q e :=
  ⟨G.nonempty,F.pos ∘ G.pos,F.ordered.comp G.ordered⟩

/-- A projection inside an already chosen field is exactly
the ordered projection by the composite field. -/
theorem read_subfield (F : Field q d) (G : Field d e) (a : Word q) :
    read (subfield F G) a = read G (read F a) := rfl

def legal (Tr : Transition S) (s s' : S) := ∃ r t, s' = Tr (r,s,t)

/-- Definition 2.8. Every actual deterministic step on the
line gives a legal successor of its central state. -/
theorem step_legal (Tr : Transition S) (a : Config ℤ S) (x : ℤ) :
    legal Tr (a x) (nextRow Tr a x) := ⟨_,_,rfl⟩

/-- Every pair satisfying the existential definition of
legality is realized by some configuration on the infinite line. -/
theorem legal_step (Tr : Transition S) (s s' : S) :
    legal Tr s s' ↔ ∃ a : Config ℤ S, a 0 = s ∧ nextRow Tr a 0 = s' := by
  constructor
  · rintro ⟨r,t,rfl⟩
    exact ⟨fun x => if x = 0 then s else if x < 0 then r else t,rfl,rfl⟩
  · rintro ⟨a,rfl,rfl⟩
    exact step_legal Tr a 0

end
end Gacs.Paper
