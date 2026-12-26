module

public import Gacs.Paper.S04.AddressTest

/-! Gács, math/0003117v2, §4.4 pp. 32–33. The block
decoder acts on the current configuration at every date as
in (4.5). It compares all starts before suppressing conflicts. -/

@[expose] public section

namespace Gacs.Paper
noncomputable section

variable {A S : Type} {B Q : ℕ}

def decodeHistory (φ : BlockCode A S Q) (v : Vacancy S) (B : ℕ)
    (h : History ℤ A) : History ℤ S :=
  fun x t => decodeConfig φ v B (atTime h t) x

def shift (a : Config ℤ S) (x : ℤ) := a (x+1)
def shiftHistory (h : History ℤ S) (x : ℤ) := h (x+1)

variable (φ : BlockCode A S Q) (v : Vacancy S) (B : ℕ)

/-- Shifting the input and taking the sliding candidate is
the same as taking the candidate at the next site. -/
theorem raw_shift (w : Config ℤ A) :
    raw φ B (shift w) = shift (raw φ B w) := by
  funext x
  change φ.decode (segment B Q (shift w) x) = φ.decode (segment B Q w (x+1))
  congr 1
  funext i
  simp only [segment,shift,seat]
  rw [add_right_comm]

/-- Shifting the whole candidate row preserves the same
conflict decision one site to the right. -/
theorem conflict_shift (w : Config ℤ S) (x : ℤ) :
    conflict v B (shift w) x ↔ conflict v B w (x+1) := by
  constructor
  · rintro ⟨y,ne,d,h⟩
    exact ⟨y+1,by omega,by rwa [add_sub_add_right_eq_sub],h⟩
  · rintro ⟨y,ne,d,h⟩
    exact ⟨y-1,by omega,by rwa [show y-1-x = y-(x+1) by omega],
      by rwa [shift,sub_add_cancel]⟩

/-- The whole configuration decoder in Definition 4.16 is
translation covariant, whether or not the input is encoded. -/
theorem decode_shift (w : Config ℤ A) :
    decodeConfig φ v B (shift w) = shift (decodeConfig φ v B w) := by
  funext x
  rw [decodeConfig,raw_shift,filterConflicts,conflict_shift]
  rfl

/-- Equation (4.5) commutes with the spatial shift and
never needs any row other than the current one. -/
theorem history_shift (h : History ℤ A) :
    decodeHistory φ v B (shiftHistory h) = shiftHistory (decodeHistory φ v B h) := by
  funext x t
  exact congrFun (decode_shift φ v B (atTime h t)) x

/-- Definition 4.19 with independently specified physical and
simulated periods and the paper's relation between body sizes.
The initial encoding must actually emit the block words. -/
structure BlockSimulation (u : Vacancy A) (T U : Time)
    (Tr : Transition A) (Tr' : Transition S) (E : Config ℤ S → Config ℤ A) : Prop where
  blocks : ∀ a, separated v (Q*B) a → lattice v (Q*B) a → emits φ v B a (E a)
  inverse : ∀ a, separated v (Q*B) a → lattice v (Q*B) a → decodeConfig φ v B (E a) = a
  source : ∀ a, separated v (Q*B) a → lattice v (Q*B) a →
    ∃! h, atTime h 0 = E a ∧ sized u B T Tr h
  acts : ∀ a, separated v (Q*B) a → lattice v (Q*B) a → ∀ h,
    atTime h 0 = E a → sized u B T Tr h → sized v (Q*B) U Tr' (decodeHistory φ v B h)

end
end Gacs.Paper
