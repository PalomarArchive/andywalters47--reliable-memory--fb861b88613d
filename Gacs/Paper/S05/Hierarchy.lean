module

public import Gacs.Paper.S04.Trickle

/-! Gács, math/0003117v2, §5.1 pp. 40–43. Composition
runs the encoding maps from the top down and the decoding
maps from the bottom up. Lean level 0 is printed level 1. -/

@[expose] public section

namespace Gacs.Paper
noncomputable section

variable {A S U : Type}

def composeCode (φ : Code S A) (ψ : Code U S) : Code U A where
  encode := φ.encode ∘ ψ.encode
  decode := ψ.decode ∘ φ.decode
  inverse := φ.inverse.comp ψ.inverse

def composeMaps (Φ : Maps A S) (Ψ : Maps S U) : Maps A U where
  encode := Φ.encode ∘ Ψ.encode
  decode := Ψ.decode ∘ Φ.decode
  project := Ψ.project ∘ Φ.project

/-- Composition preserves simulation with the same
underlying path probability and filtration at each stage. -/
theorem compose_simulations [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace U]
    {M : Medium A} {N : Medium S} {L : Medium U} {Φ : Maps A S} {Ψ : Maps S U}
    (s : Simulates M N Φ) (r : Simulates N L Ψ) :
    Simulates M L (composeMaps Φ Ψ) where
  input a e := s.input _ (r.input a e)
  output w e := r.output _ (s.output w e)
  code a e := (congrArg Ψ.decode (s.code _ (r.input a e))).trans (r.code a e)
  history h e := r.history _ (s.history h e)
  lift η f a e path init := by
    obtain ⟨ζ,g,sg,pt,it⟩ := s.lift η f _ (r.input a e) path init
    obtain ⟨χ,h,rh,pp,ii⟩ := r.lift ζ g _ e pt it
    exact ⟨χ,h,⟨rh.same_law.trans sg.same_law,rh.same_time.trans sg.same_time,
      fun ω => (rh.history ω).trans (congrArg Ψ.project (sg.history ω))⟩,pp,ii⟩

/-- The string data behind a hierarchical code. The
configuration-level requirements are specified separately.
Sizes above two implement the interior choice in 5.5. -/
structure Hierarchy (S : ℕ → Type) where
  Q : ℕ → ℕ
  interior : ∀ k, 2 < Q k
  φ : ∀ k, BlockCode (S k) (S (k+1)) (Q k)

variable {T : ℕ → Type} (H : Hierarchy T)

def size : ℕ → ℕ
  | 0 => 1
  | k+1 => H.Q k * size k

def anchor : ℕ → ℤ
  | 0 => 0
  | k+1 => anchor k - size H k

def place (k : ℕ) (z : ℤ) := anchor H k + z * size H k

def second (k : ℕ) : Fin (H.Q k) :=
  ⟨1,lt_trans (by decide) (H.interior k)⟩

def fitted (s : ∀ k, T k) :=
  ∀ k, (H.φ k).encode (s (k+1)) (second H k) = s k

/-- Every level has positive integer body size. -/
theorem size_pos (k : ℕ) : 0 < size H k := by
  induction k with
  | zero => exact Nat.one_pos
  | succ k ih => exact Nat.mul_pos (lt_trans (by decide) (H.interior k)) ih

/-- The second child of the selected parent has exactly
the selected base at the level below. -/
theorem selected (k : ℕ) : seat (anchor H (k+1)) (size H k) (second H k) = anchor H k := by
  simp [seat,anchor,second]

/-- Each selected body contains the origin. -/
theorem anchor_contains_zero (k : ℕ) : (0 : ℤ) ∈ body (anchor H k) (size H k) := by
  induction k with
  | zero => exact ⟨le_rfl,by simp [anchor,size]⟩
  | succ k ih =>
    obtain ⟨a,b⟩ := ih
    have u : 2*size H k < H.Q k*size H k :=
      Nat.mul_lt_mul_of_pos_right (H.interior k) (size_pos H k)
    constructor <;> simp only [anchor,size] <;> omega

def higher (v : ∀ k, Vacancy (T k)) (a : Config ℤ (T 0)) : ∀ k, Config ℤ (T k)
  | 0 => a
  | k+1 => decodeConfig (H.φ k) (v (k+1)) (size H k) (higher v a k)

def hierarchical (v : ∀ k, Vacancy (T k))
    (E : ∀ k, Config ℤ (T (k+1)) → Config ℤ (T k)) (a : Config ℤ (T 0)) :=
  ∀ k, codeConfig (H.φ k) (v (k+1)) (size H k) (E k) (higher H v a k)

end
end Gacs.Paper
