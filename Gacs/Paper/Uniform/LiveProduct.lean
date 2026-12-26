module

public import Gacs.Paper.S05.BinaryCode

/-! §19.1 → Packet. The identical binary Reed–Solomon code of
Example 5.15 runs once per bit-plane. The permutation gives the
physical position of each systematic or check symbol in its plane.
The error budget counts the union of physical positions across all
planes, not a separate budget for each plane. -/

@[expose] public section

namespace Gacs.Paper.RS.Stripes
open Strong (Word)
noncomputable section
variable {n t b d N : ℕ}

abbrev Place (n t b : ℕ) := Fin b → Equiv.Perm (Fin (n+2*t))
abbrev Row (b d : ℕ) := Word (b * width d)

def stripe (x : Row b d) (j : Fin b) : Word (width d) :=
  fun k => x (finProdFinEquiv (j,k))

def bundle (v : Fin b → Word (width d)) : Row b d :=
  fun k => v (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

theorem stripe_bundle (v : Fin b → Word (width d)) (j : Fin b) :
    stripe (bundle v) j = v j := by
  funext k
  simp [stripe,bundle]

theorem equal {x y : Row b d} (h : ∀ j, stripe x j = stripe y j) : x = y := by
  funext k
  obtain ⟨⟨i,q⟩,rfl⟩ := finProdFinEquiv.surjective k
  exact congrFun (h i) q

def split (v : Block (Row b d) N) (j : Fin b) := fun i => stripe (v i) j

def lane (E : Place n t b) (v : Block (Row b d) (n+2*t)) (j : Fin b) :=
  fun i => stripe (v (E j i)) j

def parallel (E : Place n t b) (g : Fin b → Block (Word (width d)) (n+2*t)) :
    Block (Row b d) (n+2*t) :=
  fun k => bundle (fun j => g j ((E j).symm k))

theorem lane_parallel (E : Place n t b) (g : Fin b → Block (Word (width d)) (n+2*t))
    (j : Fin b) : lane E (parallel E g) j = g j := by
  funext k
  simp only [lane,parallel,stripe_bundle,Equiv.symm_apply_apply]

theorem lane_apart (E : Place n t b) (j : Fin b)
    {v w : Block (Row b d) (n+2*t)} (h : apart N v w) :
    apart N (lane E v j) (lane E w j) := by
  have sub : (differences (lane E v j) (lane E w j)).image (E j) ⊆ differences v w := by
    intro i a
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp a
    rw [differs_iff] at hk ⊢
    exact fun e => hk (congrArg (fun z => stripe z j) e)
  have c := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ (E j).injective] at c
  exact c.trans h

variable (d : ℕ) (E : Place n t b) (room : n+2*t+1 ≤ 2^width d)

def encode (z : Block (Row b d) n) : Block (Row b d) (n+2*t) :=
  parallel E (fun j => (binaryCode d room).encode (split z j))

def decode (v : Block (Row b d) (n+2*t)) : Block (Row b d) n :=
  fun i => bundle (fun j => (binaryCode d room).decode (lane E v j) i)

theorem corrected (z : Block (Row b d) n) (v : Block (Row b d) (n+2*t))
    (h : apart t v (encode d E room z)) : decode d E room v = z := by
  funext i
  apply equal
  intro j
  have a := lane_apart E j h
  rw [encode,lane_parallel] at a
  rw [decode,stripe_bundle,binary_corrects d room _ _ a]
  rfl

def code : BlockCode (Row b d) (Block (Row b d) n) (n+2*t) where
  encode := encode d E room
  decode := decode d E room
  inverse z := corrected d E room z _ (by simp [apart,differences])

theorem protects : corrects (code d E room) t := corrected d E room

theorem systematic (z : Block (Row b d) n) (j : Fin b) :
    takeInfo t (lane E ((code d E room).encode z) j) = split z j := by
  unfold code
  dsimp only
  rw [encode,lane_parallel,binary_systematic]


end
end Gacs.Paper.RS.Stripes

