module

public import Gacs.Paper.Codec.Decode

/-! §§19.4,20.7, commonLatch. Two donor periods can be represented
across the same physical band. Reason on the existing executable
decoder. Only one systematic symbol carries significant data. -/

@[expose] public section

namespace Gacs.Paper.Frontier.ReceiptFusion
open RS RS.Wire
open scoped Classical
noncomputable section
variable {N t n d : ℕ}

/-- Rows at every data position except i agree with both. The received
i is from a definite period, and at most one row belongs to neither.
This covers a single spatial cut through parity or between rows. -/
def Seam (i : Fin n) (a b : Fin n → Row d) (y : Fin (n+2*t) → Row d) : Prop :=
  (∀ j, j ≠ i → y (Fin.castAdd (2*t) j) = a j ∧ a j = b j) ∧
  (y (i.castAdd (2*t)) = a i ∨ y (i.castAdd (2*t)) = b i) ∧
  (differences y (encode t a) ∩ differences y (encode t b)).card ≤ 1

/-- Recover a genuine period's i symbol in the presence of
a single torn parity row, even on the decoding radius boundary. -/
def SeamGoal : Prop :=
  ∀ {n t d : ℕ}, n+2*t+1 ≤ 2^RS.width d → ∀ (i : Fin n)
    (a b : Fin n → Row d) (y : Fin (n+2*t) → Row d),
    Seam i a b y → decode (t:=t) (n:=n) y i = a i ∨ decode (t:=t) (n:=n) y i = b i

end
end Gacs.Paper.Frontier.ReceiptFusion
