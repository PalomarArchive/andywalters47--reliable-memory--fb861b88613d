module

public import Gacs.Paper.Frontier.ReceiptFusionChoice

/-! The §11 choices are already free before the literal is installed.
Taking a sufficiently high power in that same family puts every
meaningful bit in the first row of the existing scalar encoder. -/

@[expose] public section

namespace Gacs.Paper.Frontier.ReceiptFusion
open RS RS.Wire Eleven Twelve Gacs.Paper.Uniform Live Live.Access Live.Parity Live.Parity.Height
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 2600000
variable {s : Level} {r l : ℕ}

private theorem square_le (k : ℕ) : k^2 ≤ 3^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases k with _|k
    · decide
    rcases k with _|k
    · decide
    rw [pow_succ 3]
    apply le_trans _ (Nat.mul_le_mul_right 3 ih)
    ring_nf
    omega

private theorem linear_le (k a : ℕ) (wide : 9 ≤ a) : k + 4 ≤ 4*a^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_left (a^k) wide]

theorem singleRoom (ok : Scale s.plan r) (fund : Eleven.funded s.plan)
    (funds : scalarPrice Access.fixed s.plan.h ≤ r) : compact s r := by
  let m := Fabric.multiplier (Store.coefficient Access.fixed s.plan.h) s.plan.h
  have w : m*64000 ≤ r := funds
  have p := s.plan.wide
  have h : 0 < r := by
    by_contra! h
    rw [ok.base,show r = 0 by omega] at p
    contradiction
  have rc : Fabric.count s.plan.R ≤ 12*r := by
    have l : s.plan.R ≤ s.plan.a^6 := by
      rw [ok.rate,show (6:ℕ) = 5+1 by decide,pow_succ]
      have := ok.spare
      have := ok.boxes
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    have a := Fabric.count_power l (by decide)
    have b := Fabric.count_power ok.base.le h
    rw [show Fabric.count 3 = 2 by decide] at b
    omega
  have low : Desk.stem Access.fixed s + 1 ≤ Upper.total s (Desk.slots Access.fixed s) := by
    change Desk.stem Access.fixed s + 1 ≤ Desk.stem Access.fixed s + (3+_)
    omega
  have cap : Desk.stem Access.fixed s + 1 ≤ m*(Fabric.basis s + 1) :=
    low.trans (Fabric.linear s _ _ (Store.affordable s Access.fixed))
  unfold compact
  rw [Height.width s ok,show s.P = s.plan.a^(s.n+1) from (Eleven.pack_eq _ _).1,pow_succ]
  calc
    _ ≤ m*(5*(s.n+4)*Fabric.count s.plan.R) :=
        cap.trans (Nat.mul_le_mul_left _ (Fabric.level_price s fund))
    _ ≤ m*(5*(4*s.plan.a^s.n)*(12*r)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (linear_le _ _ p)) rc)
    _ = s.plan.a^s.n * ((240*m)*r) := by ring
    _ ≤ s.plan.a^s.n * (r*r) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ ≤ s.plan.a^s.n * s.plan.a := Nat.mul_le_mul_left _ (by rw [ok.base,← sq];exact square_le _)
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide)

end
end Gacs.Paper.Frontier.ReceiptFusion
