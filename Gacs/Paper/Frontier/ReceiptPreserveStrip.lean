module

public import Gacs.Paper.Frontier.ReceiptCodeTape
public import Gacs.Paper.Frontier.ColumnDamage
public import Gacs.Paper.Frontier.RecoverReload

/-! §§5.15,19.4–5. The two 21-column intervals may straddle the low/high register boundary. Count the union over information and checks using a single physical offset. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot Loading Loading.Post
namespace Preserve
variable {s : Level} {r : ℕ}
set_option maxRecDepth 2400

def away (base : Fin 2 → ℕ) (i : ℕ) := ∀ p, i < base p ∨ base p + 21 ≤ i

def readOff (s : Level) (base : Fin 2 → ℕ) (x y : Ribbon.Ink) :=
  ∀ i h, Post.uses s i h → away base i →
    x i (Slot.box Slot.util h) = y i (Slot.box Slot.util h)

theorem covered (ok : Scale s.plan r) {base : Fin 2 → ℕ} {x y : Ribbon.Ink}
    (good : readOff s base x y) :
    apart 4 (Ribbon.wordAt (Height.checks s) (degree s r) Slot.util x)
      (Ribbon.wordAt (Height.checks s) (degree s r) Slot.util y) := by
  let m := RS.width (degree s r)
  have width := Height.width s ok
  have large : 21 ≤ m := by
    dsimp only [m]
    rw [width]
    have := Height.few s
    omega
  apply burst_apart (t:=2) (β:=2)
  refine ⟨fun p => base p/m,fun i diff => ?_⟩
  by_contra outside
  apply diff
  funext k
  have avoid : away base (m*i.val+k.val) := by
    intro p
    by_contra! bad
    exact outside ⟨p,Ribbon.one_pair large k.isLt bad.1 bad.2⟩
  have below : m*i.val+k.val < (i.val+1)*m := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm i.val]
    exact Nat.add_lt_add_left k.isLt _
  unfold Ribbon.wordAt
  split
  · rename_i h
    apply good _ false _ avoid
    change m*i.val+k.val < Height.checks s * (54*s.P)
    rw [← width]
    exact below.trans_le (Nat.mul_le_mul_right m h)
  rename_i h
  apply good _ true _ avoid
  change Height.checks s * (54*s.P) ≤ m*i.val+k.val ∧ m*i.val+k.val < (Height.checks s+8)*(54*s.P)
  rw [← width]
  constructor
  · have left := Nat.mul_le_mul_right m (Nat.le_of_not_gt h)
    rw [Nat.mul_comm i.val] at left
    exact left.trans (Nat.le_add_right _ _)
  exact below.trans_le (Nat.mul_le_mul_right m i.isLt)

end Preserve

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

