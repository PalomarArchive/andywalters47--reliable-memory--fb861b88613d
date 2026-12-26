module

public import Gacs.Paper.Frontier.WorkBandPresented

/-! §19.4. Identify the exact set of protected tape reads. Its data words occupy the low register and its parity words occupy the high register at their displaced pitches. Unused cells are unconstrained. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section
open Fourteen Fifteen Stage Stage.Ballot
open Systematic
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

open Caller.Field
namespace Post

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
variable (b : Stretch j o lo hi pivot) (on : i < j.s.Q)


open Live.Parity.Height
open _root_.Gacs.Paper.Frontier.WorkBand.Cycle

def uses (s : Level) (i : ℕ) (lane : Bool) :=
  if lane then Height.checks s * (54*s.P) ≤ i ∧ i < (Height.checks s + 8) * (54*s.P)
  else i < Height.checks s * (54*s.P)

theorem fits {s : Level} {r : ℕ} (ok : Scale s.plan r) {lane : Bool}
    (hit : uses s i lane) : i < s.Q := by
  have endAt := Height.header s ok
  have le := Nat.mul_le_mul_right (54*s.P) (Nat.le_add_right (Height.checks s) 8)
  cases lane
  · exact lt_of_lt_of_le (show i < Height.checks s * (54*s.P) from hit) (le.trans endAt)
  exact hit.2.trans_le endAt

theorem packed {s : Level} {r : ℕ} (ok : Scale s.plan r)
    {t u : ℕ} {x y : Ribbon.Ink}
    (read : ∀ i lane, uses s i lane → x i (Slot.box t lane) = y i (Slot.box u lane)) :
    Ribbon.wordAt (Height.checks s) (degree s r) t x =
      Ribbon.wordAt (Height.checks s) (degree s r) u y := by
  funext g k
  have width := Height.width s ok
  let m := RS.width (degree s r)
  have below : m*g.val+k.val < (g.val+1)*m := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm g.val]
    exact Nat.add_lt_add_left k.isLt _
  unfold Ribbon.wordAt
  split
  · rename_i h
    apply read _ false
    change m*g.val+k.val < Height.checks s * (54*s.P)
    rw [← width]
    exact below.trans_le (Nat.mul_le_mul_right m h)
  rename_i h
  apply read _ true
  change Height.checks s * (54*s.P) ≤ m*g.val+k.val ∧ m*g.val+k.val < (Height.checks s+8)*(54*s.P)
  rw [← width]
  constructor
  · have left := Nat.mul_le_mul_right m (Nat.le_of_not_gt h)
    rw [Nat.mul_comm g.val] at left
    exact left.trans (Nat.le_add_right _ _)
  exact below.trans_le (Nat.mul_le_mul_right m g.isLt)

end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading
