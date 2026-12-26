module

public import Gacs.Paper.S17.FinalColor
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

/-! §17.2. Pay actual calls and paired steps to lift the contact from modular ages. -/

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
namespace Chain
variable {r : Rims j.s} {u w z : Time} {n : ℕ}

/-- With the cut ages excluded at both ends, a unit offset
is a unit change on the ordinary integers. -/
theorem age_span {s : Level} {x y : Age s} (h : |offset x y| ≤ 1)
    (xl : x.on < s.U-1) (yl : y.on < s.U-1) :
    y.on ≤ x.on+1 ∧ x.on ≤ y.on+1 :=
  ⟨(on_upper h).resolve_right fun p => yl.ne p.2,
   (on_upper (reverse_amount h)).resolve_right fun p => xl.ne p.2⟩

/-- One switched column under an age reserve cannot drift
by more than the number of read opportunities in the attempt. -/
theorem drift (run : MemberRun j.A x a b)
    (reserve : ∀ w ∈ Set.Icc a b, (j.A.F (j.h x w)).age.on < j.s.U-1)
    (short : b ≤ a+100000*j.s.high) :
    (j.A.F (j.h x a)).age.on ≤ (j.A.F (j.h x b)).age.on+150002 ∧
    (j.A.F (j.h x b)).age.on ≤ (j.A.F (j.h x a)).age.on+150002 := by
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x run.first
  have ticks := short_grid g run (limits j.s).2.2.2.2 short
  let age (n : ℕ) := (j.A.F (j.h x (g.date n))).age
  have low n (h : n ≤ g.n) : (age n).on < j.s.U-1 :=
    reserve _ ⟨(g.point h).1,(g.point h).2.1⟩
  have diff n (h : n ≤ g.n) :
      (age 0).on ≤ (age n).on+n ∧ (age n).on ≤ (age 0).on+n := by
    induction n with
    | zero => omega
    | succ i ih =>
      have sub := Nat.le_of_succ_le h
      have n₀ := ih sub
      have paid := age_span (x:=age i) (y:=age (i+1)) (j.pin_step run g h) (low _ sub) (low _ h)
      omega
  have w := diff g.n le_rfl
  simp only [age,g.first,g.last] at w
  omega

/-- A shoulder contributes one further age per joined edge. -/
theorem row_span {f : ℕ → Cell j.s}
    (le : m ≤ n) (cells : ∀ k, m ≤ k → k ≤ n → (f k).age.on < j.s.U-1)
    (edges : ∀ k, m ≤ k → k < n → siblings (f k) (f (k+1)) true) :
    (f m).age.on ≤ (f n).age.on + (n-m) ∧
      (f n).age.on ≤ (f m).age.on + (n-m) := by
  induction n, le using Nat.le_induction with
  | base => omega
  | succ n h ih =>
    have prev := ih (fun k l r => cells k l (by omega)) (fun k l r => edges k l (by omega))
    have cost := age_span (sibling_offset (edges n h (by omega)))
      (cells _ h (by omega)) (cells _ (by omega) le_rfl)
    omega

end Chain
end Stage

end
end Gacs.Paper.Frontier
