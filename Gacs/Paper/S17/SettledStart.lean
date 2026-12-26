module

public import Gacs.Paper.S17.CapturedPeriod
public import Gacs.Paper.S17.ReadWarm
public import Gacs.Paper.Frontier.Initial

/-! §20.2. A homogeneous trial pays the whole two-dwell warm interval. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

namespace Stage.Closed
open Fifteen
variable {p : Design} {d : ℝ} {j : Stage p d} (e : j.Closed) {side : Bool}

/-- No upper stamp, even at a cold start, can spend fictitious
history before time zero. A present time-zero input is latent. -/
theorem after_start (stamp : captures j.r j.h e.y e.u) :
    2*j.s.high < e.u := by
  by_contra! brief
  have edge : e.u ≤ 0 + 2*(atLevel p.base j.n).high := by simpa only [zero_add] using brief
  have row := (stamp.2.1 0 zero_le edge).1
  let i := Nineteen.place j.s e.y 0
  have q := row.2.2 0 (show 0 < j.s.Q from lt_of_lt_of_le (by decide) (stages j.s).1)
  have h : j.present i 0 := q.1
  have first := dormant_zero h
  have m : (j.data i 0).kind = .member := q.2
  exact Kind.noConfusion (first.1.symm.trans m)

/-- Either lane on the prior warm interval is young enough
for the transition payment. No synchronous lower row is used. -/
theorem prior_low (stamp : captures j.r j.h e.y e.u) (side : Bool)
    (l : t ≤ e.u) (inside : e.u ≤ t+2*j.s.high) :
    e.reading side t + j.s.Q < j.s.U := by
  obtain ⟨present,low⟩ := stamp.2.1 t l inside
  have q := (e.slot_limits present side).1
  change 4*(stateRow j.r j.h e.y t (j.s.Q/2)).age.val ≤ 3*j.s.Q at low
  have size := (stages j.s).1
  unfold Level.U
  omega

end Stage.Closed

end
end Gacs.Paper.Frontier
