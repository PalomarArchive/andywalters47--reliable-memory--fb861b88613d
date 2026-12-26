module

public import Gacs.Paper.S10.Rectangles

/-! Definitions 10.13–10.15 and Condition 10.16 pp.102–105.
Use successive dates for dwell periods (#4045). The upper
test includes an ongoing nonvacant dwell with no next switch.
The upper application in Lemma 20.3 uses the pre-birth
interval and only the same two-period horizon as σ₂. -/

@[expose] public section

namespace Gacs.Paper.Ten

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

structure Period where
  lower : Time
  upper : Time
  pos : 0 < lower
  ordered : lower ≤ upper

inductive Computation
  | rand (j : Bool)
  | dwell
  | legalComp
  | newborn
  | legalBirth
  | trans
  | noBirth

def wide : Computation → Bool
  | .newborn | .legalBirth | .trans | .noBirth => true
  | _ => false

def bound (e : ℝ) : Computation → ℝ≥0∞
  | .rand _ => ENNReal.ofReal (1/2+e)
  | _ => 0

variable {S D : Type} (L : Alphabet S D) (Tr : Input S → D) (B : ℕ) (P : Period)
    (h : History ℤ S) (x : ℤ) (a : Time)

def dates12 (u v : Time) :=
  (if a = 0 ∧ L.present (h x 0) then u = 0 else Seven.nextSwitch h x a u) ∧
    L.present (h x u) ∧ Seven.nextSwitch h x u v ∧ v ≤ a+2*P.upper

def date0 (u : Time) :=
  ¬L.present (h x (a+P.upper)) ∧ Seven.nextSwitch h x (a+P.upper) u ∧ u ≤ a+2*P.upper

def validStep (v : Time) :=
  ∃ s, leftValue h x v s ∧ allowed L Tr s (h x v)

def atomic (u v : Time) :=
  ∃ t, u < t ∧ t+P.lower/4 ≤ v ∧
    produced L Tr (neighborhood L B (atTime h t) x) (h x v)

/-- §20.2 uses the actual σ₁, σ₂ of §10.13.
Any consecutive short period admits such an anchor. -/
def short :=
  ∃ u v, dates12 L P h x a u v ∧ v < u+P.lower

/-- Recenter an unfinished wait at its initial observation. An
earlier anchor is allowed, for example at the start of a three-call
reservation. FullDwell recovers the off-center observation on
translated supports. Every physical upper bound keeps its old length. -/
def long :=
  ∃ u v, a ≤ u ∧ active P.upper a u ∧ active P.upper a v ∧ L.present (h x u) ∧
    u+P.upper ≤ v ∧ ¬∃ t, u < t ∧ t ≤ v ∧ switch h x t

/-- A call to Create needs a visible occupied sender. Keep the literal
§10.12 output test as a separate conjunct. With §14.4 an empty port or a
masked latent port also passes that output test on an empty center. -/
def bid (j : Bool) (v s : S) :=
  (L.present v ∧ v ∉ L.latent) ∧ potential L Tr j v s

/-- Variant of the creator test with the original left input and
occupancy at the birth date. The printed lifetime stays in creator. -/
def creatorAt (_l σ : Time) (j : Bool) :=
  let y := shift x j B
  (∃ v, leftValue h y σ v ∧ potential L Tr j v (h x σ)) ∧ L.present (h y σ)

/-- The actual birth test also requires a live sender at the left limit. -/
def byArm (_l σ : Time) (j : Bool) :=
  let y := shift x j B
  (∃ v, leftValue h y σ v ∧ bid L Tr j v (h x σ)) ∧ L.present (h y σ)

theorem byArm.creator {l σ : Time} {j : Bool} (e : byArm L Tr B h x l σ j) :
    creatorAt L Tr B h x l σ j := by
  obtain ⟨⟨v,k,_,p⟩,s⟩ := e
  exact ⟨⟨v,k,p⟩,s⟩

def printedNoBirth :=
  (∀ t, a ≤ t → t ≤ a+3*P.upper → ¬L.present (h x t)) ∧
  (∀ t, a ≤ t → t ≤ a+2*P.upper → ∃ j s, potential L Tr j (h (shift x j B) t) s) ∧
  (∀ t, a ≤ t → t ≤ a+3*P.upper → ∀ y, 0 < |y-x| → |y-x| < B → ¬L.present (h y t))

/-- In §10.16(f) simultaneous potential at vacant inputs is not
a command for spontaneous birth. Only a live port bids in the race. -/
def alternatingNoBirth :=
  (∀ t, a ≤ t → t ≤ a+3*P.upper → ¬L.present (h x t)) ∧
  (∀ t, a ≤ t → t ≤ a+2*P.upper → ∃ j s, bid L Tr j (h (shift x j B) t) s) ∧
  (∀ t, a ≤ t → t ≤ a+3*P.upper → ∀ y, 0 < |y-x| → |y-x| < B → ¬L.present (h y t))

/-- Variant of §10.16(f)(ii) with one fixed side through the whole wait.
The wait is five upper periods, and the test is passed only on a region
which is clear two bodies to either side over the first three periods. With
at most two separate lower hits in such a region, some stretch of the wait
is long enough for one undisturbed attempt of the sender. The first two
periods of the history are left out: every use of the test starts later. -/
def noBirth :=
  2*P.upper ≤ a ∧
  (∀ t, a ≤ t → t ≤ a+5*P.upper → ¬L.present (h x t)) ∧
  (∃ j, ∀ t, a ≤ t → t ≤ a+5*P.upper → ∃ s, bid L Tr j (h (shift x j B) t) s) ∧
  (∀ t, a ≤ t → t ≤ a+5*P.upper → ∀ y, 0 < |y-x| → |y-x| < B → ¬L.present (h y t)) ∧
  (∀ y, |y-x| ≤ 2*(B:ℤ) → ∀ b, a ≤ b → b ≤ a+3*P.upper → clear L B P.upper h y b true)

/-- Variant of §10.16(d). A birth without a creator needs the full
spatial clearance on a nonempty open interval ending at the birth.
An arm must bid at the left limit and be present at birth. -/
def isolatedBefore (σ : Time) :=
  ∃ r < σ, ∀ t, r < t → t < σ → ∀ y, L.present (h y t) →
    Disjoint (Set.Ico (x-2*B) (x+3*B)) (body y B)

def failure : Computation → Prop
  | .rand j => ∃ u v, dates12 L P h x a u v ∧ L.rand (h x v) = j
  | .dwell => short L P h x a
  | .legalComp => ∃ u v, dates12 L P h x a u v ∧ ¬validStep L Tr h x v
  | .newborn => ∃ v, date0 L P h x a v ∧
      ¬((∃ j, byArm L Tr B h x P.lower v j) ∨ isolatedBefore L B h x v)
  | .legalBirth => ∃ v, date0 L P h x a v ∧ ¬validStep L Tr h x v
  | .trans => (∃ u v, dates12 L P h x a u v ∧ ¬atomic L Tr B P h x u v) ∨
      ∃ y, |y-x| ≤ (B:ℤ) ∧ long L P h y a
  | .noBirth => noBirth L Tr B P h x a

def violation (i : Computation) :=
  clear L B P.upper h x a (wide i) ∧ failure L Tr B P h x a i

/-- In an occupied starting state the robust pair gives
exactly the primitive pair, with extra occupancy and deadline
checks. Only occupancy at date zero matters for this statement. -/
theorem dates_primitive {u v : Time} (initial : L.present (h x 0)) (d : dates12 L P h x a u v) :
    Seven.pairAt h x a u v := by
  simp only [dates12,initial,and_true] at d
  exact ⟨d.1,d.2.2.1⟩

/-- The direct dwell test is the centered short event. -/
theorem short_central (p : short L P h x a) :
    failure L Tr B P h x a .dwell := p

/-- The upper waiting test shares the wider computation
rectangle. The charging center can be one body away. -/
theorem long_near {y : ℤ} (b : |y-x| ≤ (B:ℤ)) (p : long L P h y a) :
    failure L Tr B P h x a .trans := Or.inr ⟨y,b,p⟩

/-- In particular the upper waiting test includes its center. -/
theorem long_central (p : long L P h x a) :
    failure L Tr B P h x a .trans := long_near L Tr B P h x a (by simp) p

/-- Every deterministic computation prohibition has price zero. -/
theorem zero_price {i : Computation} (other : ∀ j, i ≠ .rand j) (e : ℝ) : bound e i = 0 := by
  cases i with
  | rand j => exact False.elim (other j rfl)
  | _ => rfl

end
end Gacs.Paper.Ten
