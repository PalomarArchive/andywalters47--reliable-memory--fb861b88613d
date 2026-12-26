module

public import Cont.Whichcase
public import Cont.Sizes
public import Cont.Crossed

/-! **The sizes of the parts of a window**, in colony widths of upper dwells. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control Kept132
open scoped Classical ENNReal
noncomputable section
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val}

/-- The dates of the look-back before a strip. -/
def backN {p : Design} {d : ℝ} (j : Stage p d) : ℕ := 3000000000*(j.s.Q*highN j.s)

theorem bank_size (j : Stage (Assembly.receiver.design g) g.val) (wide : 160000000000000000 ≤ j.s.Q) (B : ℕ) :
    bankN j B ≤ ripeN j+132*(B*highN j.s)+200000000000000*(j.s.Q*highN j.s) := by
  have H := highN_pos j
  have hq := Nat.mul_le_mul_right (highN j.s) wide
  have e2 : (132*(B+30000*j.s.Q+1000000000000*j.s.Q+j.s.Q)+737*j.s.Q+2)*highN j.s =
      132*(B*highN j.s)+132000003960869*(j.s.Q*highN j.s)+2*highN j.s := by ring
  have t : topN j ≤ (132*(13200000001*j.s.Q)+737*j.s.Q+2)*highN j.s := Nat.mul_le_mul_right _ (by
    have : growAt j.s = j.s.U-10200000000*j.s.Q-3000000000*j.s.Q := rfl
    omega)
  have e1 : (132*(13200000001*j.s.Q)+737*j.s.Q+2)*highN j.s = 1742400000869*(j.s.Q*highN j.s)+2*highN j.s := by ring
  have e3 : (j.s.Q+1)*(136*highN j.s) = 136*(j.s.Q*highN j.s)+136*highN j.s := by ring
  have e4 : j.s.Q*(266*highN j.s) = 266*(j.s.Q*highN j.s) := by ring
  have wu : warmup j = 50*highN j.s := rfl
  have sk : Window.seekN j = 98000000000*(j.s.Q*highN j.s) := rfl
  have ct : cutN j = 1000000000*(j.s.Q*highN j.s) := rfl
  have hl : healN j = 8151000000000*highN j.s := rfl
  unfold bankN swiftB shortB roundM mendN passM passN topM
  rw [e2,e3,e4,wu,sk,ct,hl]
  rw [e1] at t
  omega

theorem back_size {p : Design} {d : ℝ} (j : Stage p d) {lo : Time} {a : ℕ} (wide : 160000000000000000 ≤ j.s.Q) (l : lo ≤ date a 0) :
    lo+2*j.s.high+attribSpan j.s+400*j.s.high ≤ date a (backN j) := by
  have H := highN_pos j
  have hq := Nat.mul_le_mul_right (highN j.s) wide
  have ac : 6*armCost ≤ 2700000000 := by
    norm_num [armCost,healSpan,outCost,returnCost,markDelay,p₂,p₀,delta]
  have e : attribSpan j.s = (((6*armCost*j.s.Q+1197*j.s.Q)*highN j.s:ℕ):Time) := by
    unfold attribSpan destruction tau
    rw [← high_cast,show p₁ = 132 from rfl]
    push_cast
    ring
  have m := Nat.mul_le_mul_right (highN j.s) (Nat.mul_le_mul_right j.s.Q ac)
  have e1 : 2700000000*j.s.Q*highN j.s = 2700000000*(j.s.Q*highN j.s) := by ring
  rw [e1] at m
  have key : 2*highN j.s+(6*armCost*j.s.Q+1197*j.s.Q)*highN j.s+400*highN j.s ≤ backN j := by
    have : (6*armCost*j.s.Q+1197*j.s.Q)*highN j.s = 6*armCost*j.s.Q*highN j.s+1197*(j.s.Q*highN j.s) := by ring
    unfold backN
    omega
  have k : (2*j.s.high+attribSpan j.s+400*j.s.high:Time) ≤ ((backN j:ℕ):Time) := by
    rw [e,← high_cast]
    exact_mod_cast key
  have ed : date a (backN j) = date a 0+((backN j:ℕ):Time) := by unfold date; push_cast; ring
  rw [ed]
  calc lo+2*j.s.high+attribSpan j.s+400*j.s.high = lo+(2*j.s.high+attribSpan j.s+400*j.s.high) := by ring
    _ ≤ _ := add_le_add l k

end
end Gacs.Paper.SteadyBirth
