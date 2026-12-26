module

public import Gacs.Paper.S04.Media

/-! Gács, math/0003117v2, §§4.3–4.4, pp. 31–32. Use the
length-Q word shifted by i in Definition 4.15, as in the
examples below it. Equation (4.4) is evaluated at every
integer base, including unaligned bases. The conflict check
compares distinct candidates. See GENESIS board #3987. -/

@[expose] public section

namespace Gacs.Paper
open scoped Classical
noncomputable section

variable {A S : Type} {B Q : ℕ}

def overlapFree (φ : BlockCode A S Q) (v : Vacancy S) :=
  ∀ w : ℕ → A, ∀ i : ℕ, 0 < i →
    accepted φ v (fun j => w j.val) →
    accepted φ v (fun j => w (i+j.val)) → Q ≤ i

def segment (B Q : ℕ) (w : Config ℤ A) (x : ℤ) : Block A Q :=
  fun j => w (seat x B j)

def emits (φ : BlockCode A S Q) (v : Vacancy S) (B : ℕ)
    (a : Config ℤ S) (w : Config ℤ A) :=
  ∀ x, occupied v (a x) → segment B Q w x = φ.encode (a x)

def raw (φ : BlockCode A S Q) (B : ℕ) (w : Config ℤ A) (x : ℤ) :=
  φ.decode (segment B Q w x)

def conflict (v : Vacancy S) (width : ℕ) (a : Config ℤ S) (x : ℤ) :=
  ∃ y, y ≠ x ∧ |y-x| < width ∧ occupied v (a y)

def filterConflicts (v : Vacancy S) (width : ℕ) (a : Config ℤ S) (x : ℤ) :=
  if occupied v (a x) ∧ conflict v width a x then v.vac else a x

def decodeConfig (φ : BlockCode A S Q) (v : Vacancy S) (B : ℕ) (w : Config ℤ A) :=
  filterConflicts v (Q*B) (raw φ B w)

def codeConfig (φ : BlockCode A S Q) (v : Vacancy S) (B : ℕ)
    (E : Config ℤ S → Config ℤ A) (w : Config ℤ A) :=
  E (decodeConfig φ v B w) = w ∧ coversLine v (Q*B) (decodeConfig φ v B w)

variable {φ : BlockCode A S Q} {v : Vacancy S} {a : Config ℤ S} {w : Config ℤ A}
    {x : ℤ}

/-- Before checking conflicts, each actual occupied upper site
decodes correctly by the string code identity. -/
theorem raw_emits (enc : emits φ v B a w) (on : occupied v (a x)) :
    raw φ B w x = a x := by
  rw [raw,enc x on,φ.inverse]

/-- A surviving cell was already present in the candidate row
and had no other occupied candidate closer than the body width. -/
theorem survives (live : occupied v (filterConflicts v B a x)) :
    occupied v (a x) ∧ ¬conflict v B a x := by
  unfold filterConflicts at live
  split at live
  next => exact (live v.empty).elim
  next no => exact ⟨live,fun bad => no ⟨live,bad⟩⟩

/-- The decoder always produces nonintersecting bodies,
even when the input is arbitrary. This is the spacing claim
at the bottom of p. 32. -/
theorem separated_decode (φ : BlockCode A S Q) (v : Vacancy S) (B : ℕ) (w : Config ℤ A) :
    separated v (Q*B) (decodeConfig φ v B w) := by
  intro x y hx hy lt
  by_contra! overlap
  exact (survives hx).2 ⟨y,lt.ne',by rw [abs_of_pos (sub_pos.mpr lt)]; omega,
    (survives hy).1⟩

/-- A legal configuration is unchanged by the conflict test
alone, even when several vacant symbols are distinguished. -/
theorem filter_legal (good : separated v B a) : filterConflicts v B a = a := by
  funext y
  apply ite_eq_right
  rintro ⟨hy,x,ne,close,hx⟩
  rw [abs_lt] at close
  rcases lt_or_gt_of_ne ne with l | r
  · have := good x y hx hy l; omega
  · have := good y x hy hx r; omega

/-- Under exact emission, the only possible loss of a true
cell is a raw conflict at its base. -/
theorem retained_iff (enc : emits φ v B a w) (on : occupied v (a x)) :
    decodeConfig φ v B w x = a x ↔ ¬conflict v (Q*B) (raw φ B w) x := by
  have e := raw_emits enc on
  constructor
  · intro h
    have live : occupied v (decodeConfig φ v B w x) := h.symm ▸ on
    exact (survives live).2
  · intro no
    rw [decodeConfig,filterConflicts,ite_eq_right (fun h => no h.2),e]

/-- A sufficient, explicitly restricted form of Proposition
4.17. Vacant positions must give their actual vacant symbols
in the sliding test. True cells are handled by the code law,
and disjointness is then enough for the conflict check. -/
theorem recovered_configuration (enc : emits φ v B a w) (good : separated v (Q*B) a)
    (gaps : ∀ x, a x ∈ v.vacant → raw φ B w x = a x) :
    decodeConfig φ v B w = a := by
  have e : raw φ B w = a := by
    funext x
    by_cases live : occupied v (a x)
    · exact raw_emits enc live
    · exact gaps x (not_not.mp live)
  rw [decodeConfig,e,filter_legal good]

end
end Gacs.Paper
