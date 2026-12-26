module

public import Gacs.Paper.S17.RidgePorts
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! §17.2. Cost of preserving the exterior clocks. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}
namespace RecoveryWindow.Urgent
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b) {r : Rims j.s}
include q

/-- Each old column away from the facing pitches spends at most one age per actual call. -/
theorem ridge_sum (f : funded j.s) (cover : e.contained r)
    (ext : flank (j:=j) r k) (fixed : ¬lip (j:=j) r k)
    (run : MemberRun j.A (Nineteen.place j.s e.y k) b t)
    (stop : t ≤ e.v) (time : t ≤ b+200000*j.s.high)
    (seen : ∀ n, flank (j:=j) r n → ∀ w ∈ Set.Ico a t, e.durable n w) :
    (stateRow j.r j.h e.y t k).age.on ≤
      (stateRow j.r j.h e.y b k).age.on + 210000 := by
  let y := Nineteen.place j.s e.y k
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite y y run.first
  have limit : g.n ≤ 210000 := by
    by_contra! long
    have k : 209999+1 < g.n := long
    have spend := interior_toll g run 209999 k
    have d := le_of_add_le_add_left (spend.trans ((g.point k.le).2.1.trans time))
    have ratio : 402*j.s.high ≤ 403*j.s.low := by
      unfold Level.high Level.low
      exact_mod_cast j.s.plan.lock_cost j.s.n
    have pos : 0 < j.s.low := j.M.P.pos
    change (↑(209999:ℕ):Time)*j.s.low ≤ _ at d
    simp only [← NNReal.coe_le_coe,← NNReal.coe_lt_coe,NNReal.coe_mul,NNReal.coe_ofNat,
      NNReal.coe_natCast,NNReal.coe_zero] at d ratio pos
    norm_num at d
    linarith
  let age (l : ℕ) := (j.A.F (j.A.h y (g.date l))).age.on
  have one (l : ℕ) (lt : l < g.n) : age (l+1) ≤ age l+1 := by
    by_cases eq : j.A.h y (g.date (l+1)) = j.A.h y (g.date l)
    · unfold age; rw [eq]; omega
    obtain ⟨u,act,hold⟩ := PairGrid.active (A:=j.A) g run lt eq
    have prev := g.point lt
    have minStart : a+j.s.high ≤ b := by
      have h := q.land.near
      rw [two_mul] at h
      exact (add_le_add_right le_self_add _).trans h.le
    have low : a < u := lt_of_add_lt_add_right ((minStart.trans prev.1).trans_lt act.short)
    have high := act.before.trans_le prev.2.1
    have links := q.ridge_ports f cover ext fixed ⟨low.le,high.le.trans stop⟩
      (fun n g w d => seen n g w ⟨d.1,d.2.trans_lt high⟩)
    have state := seen k ext u ⟨low.le,high⟩
    have step := (j.whole_writeOn (j.physical (atTime j.h u) y _ act.called)
      state.1 links state.2).2
    change age (l+1) ≤ (j.A.F (j.A.h y u)).age.on + 1 at step
    rw [hold] at step
    exact step
  have sum (n : ℕ) (l : n ≤ g.n) : age n ≤ age 0+n := by
    induction n with
    | zero => simp
    | succ n ih => exact (one n l).trans (Nat.add_le_add_right (ih (Nat.le_of_succ_le l)) _)
  have out := (sum g.n le_rfl).trans (Nat.add_le_add_left limit _)
  simp only [age,g.first,g.last] at out
  exact out

end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
