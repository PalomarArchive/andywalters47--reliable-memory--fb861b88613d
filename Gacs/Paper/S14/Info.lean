module

public import Gacs.Paper.S14.FirstLevel

/-! §14.3, Condition 14.8 and D14.9. The code is
the Info portion of 19.4. A particular latent upper
letter must be selected consistently, not merely one
unrelated letter per local assignment. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {A D : Type} (L : Ten.Alphabet A D)
    (α : BlockCode (Info s) A s.Q)

def addr (x : Cell s) : Fin s.Q :=
  ⟨(index x.toHead).toNat,by
    obtain ⟨_,_⟩ := (located 0 x.toHead).1
    omega⟩

/-- The code symbol used by a cell has exactly its
own address residue, including on negative arms. -/
theorem residue (x : Cell s) : ((addr x).val:ℤ) = index x.toHead :=
  Int.toNat_of_nonneg (located 0 x.toHead).1.1

def carries (x : Cell s) := x.kind = .germ ∨ ∃ j, x.kind = .growth j

def refresh (a : A) (x : Cell s) (u : Info s) :=
  if carries x then α.encode a (addr x) else u

/-- On a Growth or Germ record one update puts
the designated latent symbol in place for any old
information. The other kinds are unchanged. -/
theorem correct_info {a : A} (b : a ∈ L.latent) (x : Cell s) (u : Info s) :
    (carries x → ∃ y ∈ L.latent, refresh α a x u = α.encode y (addr x)) ∧
    (¬carries x → refresh α a x u = u) := by
  exact ⟨fun h => ⟨a,b,by simp [refresh,h]⟩,fun h => by simp [refresh,h]⟩

/-- With a single intended upper letter throughout,
correcting every position yields exactly its word
in the Info code and the static decoding recovers it. -/
theorem full_info (c : ℕ → Cell s) (u : Block (Info s) s.Q) (y : Fin s.Q → A)
    (p : Thirteen.full c) (k : ∀ i < s.Q, carries (c i))
    {a : A} (agree : ∀ i, y i = a) :
    let v := fun i => refresh α (y i) (c i.val) (u i)
    v = α.encode a ∧ α.decode v = a := by
  have w : (fun i => refresh α (y i) (c i.val) (u i)) = α.encode a := by
    funext i
    have d : addr (c i.val) = i := by
      apply Fin.ext
      simp [addr,p.2 i.val i.isLt]
    rw [refresh,ite_eq_left (k _ i.isLt),agree,d]
  exact ⟨w,by rw [w]; exact α.inverse _⟩

/-- For variant one, a selector depending only
on color gives a common latent word throughout any
such full domain. This supplies no packet algorithm
or proof about the historical decoder. -/
theorem based_on_color (c : ℕ → Cell s) (u : Block (Info s) s.Q)
    (y : Bool → A) (l : ∀ b, y b ∈ L.latent)
    (p : Thirteen.full c) (k : ∀ i < s.Q, carries (c i)) :
    α.decode (fun i => refresh α (y (c i.val).color) (c i.val) (u i)) ∈ L.latent := by
  rw [(full_info α c u (fun i => y (c i.val).color) p k
    (a := y (c 0).color) (fun i => congrArg y (same_color p.1 i.isLt))).2]
  exact l _

/-- The endcell test 14.2 is exactly equality of
the encoded coordinate with the chosen end address. -/
theorem end_iff (j : Bool) (x : Cell s) :
    endCell j x.toHead ↔ ((addr x).val:ℤ) = endAddr s j := by
  rw [residue]; rfl

end
end Gacs.Paper.Fourteen
