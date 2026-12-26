module

public import Gacs.Paper.Gap15.ClockSplitEnd

/-! G · §16.4 → §20.2. Throughout the short interval covering Finish, a member that starts near the end can only be in the old or the new age band. Direction of its unit steps is not assumed. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}


open Fifteen Gap15

def edgeAge (n : ℕ) (a : Age s) :=
  a.val ≤ n ∨ s.U ≤ a.val + n

theorem stays_edge {x y : Age s} (h : edgeAge n x)
    (move : |offset x y| ≤ 1) : edgeAge (n+1) y := by
  have up := ordinary_upper move
  have down := ordinary_upper (reverse_amount move)
  unfold edgeAge at *
  unfold reverseCut at *
  omega

theorem edge_drift (r : MemberRun j.A x a b)
    (length : b ≤ a+(n:Time)*j.s.high)
    (h : edgeAge k (j.A.F (j.h x a)).age) :
    edgeAge (k+2*n+2) (j.A.F (j.h x b)).age := by
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x r.first
  have cap := j.grid_span r g length
  let age (i : ℕ) := (j.A.F (j.h x (g.date i))).age
  have up (i : ℕ) (l : i ≤ g.n) : edgeAge (k+i) (age i) := by
    induction i with
    | zero => simpa only [age,g.first,Nat.add_zero] using h
    | succ i ih =>
      exact stays_edge (ih (Nat.le_of_succ_le l)) (j.pin_step r g l)
  have last := up g.n le_rfl
  simp only [age,g.last] at last
  unfold edgeAge at last ⊢
  omega

set_option exponentiation.threshold 6000 in
set_option maxRecDepth 4000 in
theorem split_room (s : Level) (room : Lift21.wideEnough ≤ s.plan.R) :
    3 * newRange s ≤ s.U := by
  have pay := Nat.mul_le_mul_right s.Q
    ((by decide : 10^16 ≤ Lift21.wideEnough).trans room)
  have b := (period_factors s.plan.large s.n).1
  rw [Twelve.elapsed] at b
  change _ + s.plan.R*s.Q = p₁*s.U at b
  unfold newRange
  norm_num [p₁,p₀] at b pay
  omega

def newClock (s : Level) (a : Age s) := a.val < newRange s

theorem must_cross {x y : Age s} (edge : edgeAge (newRange s-2) x)
    (old : ¬newClock s x) (fresh : newClock s y)
    (move : |offset x y| ≤ 1) (space : 3 * newRange s ≤ s.U) :
    x.val = s.U-1 ∧ y.val = 0 := by
  have down := ordinary_upper (reverse_amount move)
  have q := (stages s).1
  unfold reverseCut at down
  unfold edgeAge newClock newRange at *
  omega

end Stage

end
end Gacs.Paper.Frontier
