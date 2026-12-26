module

public import Gacs.Paper.S17.RidgeMeter

/-! A sufficient history condition for all calls from the first protected exterior through the terminal read. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}
variable {r : Bool} {y : ℤ} {u : Time} {n : ℕ}

abbrev slowLeft (j : Stage p d) (x : ℤ) (a : Time) :=
  (j.cell (j.A.h x a)).2.slowWait.val

/-- The implication is local to real reads in a deep old run. It
places no restriction on the first forty-four periods. -/
def metered (j : Stage p d) (x : ℤ) (a b : Time) :=
  ∀ u t, a+44*j.s.high ≤ u → u ≤ t → t ≤ b → producedAt j.A x u t →
     j.dieLeft x t < 264 → j.slowLeft x u ≤ 264 ∧ j.slowLeft x t ≤ 264

/-- A critical reading of a full service cannot be reached before
the rear depth has arrived. This also covers clipped updates. -/
theorem far_handoff (run : MemberRun j.A x a b)
    (start : j.slowLeft x a = 2838) (endpoint : j.slowLeft x b = 265) :
    a+45*j.s.high ≤ b := by
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x run.first
  have spend : j.slowLeft x a ≤ j.slowLeft x b+g.n :=
    j.spent_run run g (fun w => w.slowWait.val) spend_slow
  have l : 68+1 < g.n := by omega
  have ratio : 2*j.M.P.upper ≤ 3*j.M.P.lower := (limits j.s).2.2.2.2
  have low : 45*j.M.P.upper ≤ (↑(68:ℕ):Time)*j.M.P.lower := by
    simp only [← NNReal.coe_le_coe,NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_natCast] at ratio ⊢
    norm_num
    linarith [NNReal.coe_nonneg j.M.P.upper]
  exact (add_le_add_right low _).trans ((interior_toll g run 68 l).trans (g.point l.le).2.1)

/-- Charge every switch from an actual reset. The only critical
transition needs the deep-face hypothesis, after it has become valid. -/
theorem meter_run (run : MemberRun j.A x a b) (g : PairGrid j.A.h x x a b)
    (start : j.slowLeft x a = 2838) (paid : j.metered x a b) :
    holdCost (j.cell (j.A.h x a)).2 ≤ holdCost (j.cell (j.A.h x b)).2 + g.n := by
  let costAt := fun y => holdCost (j.cell (j.A.h x y)).2
  have step (k) (l : k < g.n) :
      costAt (g.date k) ≤ costAt (g.date (k+1)) + 1 := by
    by_cases c : j.A.h x (g.date (k+1)) = j.A.h x (g.date k)
    · dsimp only [costAt]
      rw [c]
      exact Nat.le_succ _
    obtain ⟨v,e,eq⟩ := PairGrid.active (A:=j.A) g run l c
    have h := g.point l.le
    have old : (j.cell (j.A.h x v)).2.kind.live := by
      rw [eq]
      exact run.active ⟨h.1,h.2.1⟩
    have d := g.point (i:=k+1) l
    dsimp only [costAt]
    rw [←eq]
    refine spend_meter (j.physical (atTime j.A.h v) x _ e.called) old
      (run.active ⟨d.1,d.2.1⟩) ?_
    intro atMark
    change j.slowLeft x v = 265 at atMark
    have e' : j.slowLeft x (g.date k) = 265 := by
      unfold slowLeft at atMark ⊢
      rwa [←eq]
    have far := far_handoff (run.during le_rfl h.1 h.2.1) start e'
    have late : a+44*j.s.high ≤ v := by
      apply le_of_add_le_add_right (a:=j.s.high)
      rw [add_assoc,show 44*j.s.high+j.s.high=45*j.s.high by ring]
      exact far.trans ((g.increasing (Nat.le_succ _)).trans e.short.le)
    by_contra! early
    have charge := (paid v _ late e.before.le d.2.1 e.called early).1
    omega
  have cost (k) (l : k ≤ g.n) : costAt a ≤ costAt (g.date k) + k := by
    induction k with
    | zero => rw [g.first,Nat.add_zero]
    | succ k ih =>
      have := ih (Nat.le_of_succ_le l)
      have := step k l
      omega
  have out := cost _ le_rfl
  rw [g.last] at out
  exact out
end Stage

end
end Gacs.Paper.Frontier
