module

public import Gacs.Paper.S11.Restoration

/-! #4867. Delete only whole islands disjoint from the startup band. The original lift and islands remain the ordinary stack.
A fixed path law pays both prices on each translated, possibly clipped,
§7 support. No regularity of the decoded history is an input. -/

@[expose] public section

namespace Gacs.Paper
open MeasureTheory
open scoped Classical ENNReal
noncomputable section

namespace Ten
def band (s t : Size) (p : Point) : Prop :=
  1 + 100*s.T ≤ (⌊-p.2⌋₊:ℝ) ∧ (⌊-p.2⌋₊:ℝ) ≤ 3*t.T

def boot (s t : Size) (D : Marks) : Marks :=
  {p | p ∈ D ∧ ∀ A, Island s t D A → (∀ q ∈ A, ¬band s t q) → p ∉ A}

def LinkedDeletion : Prop :=
  ∀ (s t : Size) (D : Marks) (p q : Point),
    p ∈ D → p ∉ boot s t D → link t p q → q ∉ boot s t D

def startup {k : ℕ} (L : Scales) (Tr : Seven.MarkedRule k) :
    ℕ → Seven.Paths (k+1) → Marks
  | 0 => marks Tr
  | n+1 => fun w => boot (L.size n) (L.size (n+1)) (startup L Tr n w)

def StartupLocal : Prop :=
  ∀ {k : ℕ} (L : Scales) (Tr : Seven.MarkedRule k) (n : ℕ),
    View (startup L Tr n) (radius L n) (future L n) ∧
    Observations (L.size n) (startup L Tr n) ∧
    ∀ w p, 1+10*(L.size n).T ≤ -p.2 →
      (p ∈ startup L Tr n w ↔ p ∈ islands L Tr n w)
end Ten

namespace Eleven
def StartupPrices : Prop :=
  ∀ {R : ℕ} [Band R] (r : 23 ≤ R) {k : ℕ} (Tr : Seven.MarkedRule k)
    {P : Seven.Wide.Noise (k+1)} {u q : ℝ},
    0 < u → u ≤ threshold R → 0 < q → q ≤ 1 → Seven.Nearby Tr P (q*u^2) →
    ∀ n, Ten.restores P (size r n) (Ten.islands (scales r) Tr n)
        (ENNReal.ofReal (q * error R u n ^ 2 / 4)) ∧
      Ten.restores P (size r n) (Ten.startup (scales r) Tr n)
        (ENNReal.ofReal (q * error R u n / 2))
end Eleven

end
end Gacs.Paper
