module

public import Gacs.Paper.Frontier.ReceiptWindow

/-! §19.4. At an interior local deadline the gate has really stopped, provided that all observed late ages were safe or silent. All receive addresses are still before Compute. This is a per-pitch statement without a synchronized decision time. -/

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

namespace Post

structure Gate (j : Stage D δ) (o : ℤ) (lo hi : Time) (i : ℕ) (v : Time) : Prop where
  time : v ∈ Set.Icc lo hi
  early : ∀ k, k < j.s.Q → heightAt j o k v < j.s.compute
  closed : (memory j o i v).latch.receiving = false
  paid : 1024 ≤ j.s.plan.K → 4*j.s.Q+5642 < heightAt j o i v

def limit (s : Level) := Live.margin s + 3*s.Q

theorem space (s : Level) (room : 400000000 ≤ s.plan.R) :
    2*s.Q < limit s ∧ Live.margin s ≤ limit s ∧ limit s+1+s.Q < s.compute := by
  have one := (stages s).1
  have tier : Live.margin s ≤ s.compute / s.plan.R := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    change s.plan.K*s.Q*s.plan.R ≤ s.plan.K*s.plan.R*s.next.P*s.Q
    rw [mul_right_comm]
    have pos := (Eleven.lengths s.plan (s.n+1)).2.2.1
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ pos)
  have r := (Nat.le_div_iff_mul_le (by omega : 0 < s.plan.R)).mp tier
  have g : 2 * Live.margin s ≤ s.compute := (Nat.mul_le_mul_left _ (show 2 ≤ s.plan.R by omega)
    |>.trans r) |> (Nat.mul_comm _ _).trans_le
  have budget := compute s room
  unfold limit
  omega

end Post
open Caller.Field
namespace Post

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
variable (b : Stretch j o lo hi pivot) (on : i < j.s.Q)

variable {n : ℕ}
include b on

end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading

