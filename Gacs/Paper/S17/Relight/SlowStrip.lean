module

public import Gacs.Paper.S17.Relight.SlowMark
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

/-! §17.2. The commonOn observation interval, starting at any admissible date. -/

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

namespace RecoveryWindow
variable {e : j.RecoveryWindow}



namespace Slow
variable {r : Rims j.s} {u w z : Time} {dir : Bool}


/-- The existing five-period test covers every opening date that
leaves this much time. Use the same spatial bound as watch_attempt. -/
theorem watch (hit : e.impact v) (length : v+60000000*j.s.high < e.v)
    (va : v ≤ a) (fin : b ≤ v+60000000*j.s.high) :
    j.watchedRow e.y (purged j.A a) (b) := by
  have clean := e.healing_area hit length
  have warm : 2*j.A.M.P.upper ≤ v+20*j.s.high :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 20) zero_le) le_add_self
  have start := watch_open (j:=j) va
  have ok : 3*j.A.M.P.upper ≤ purged j.A a := le_add_self.trans start
  intro k on
  refine ⟨ok,?_⟩
  intro y near w back speed
  have prior : v+20*j.s.high < w :=
    lt_of_add_lt_add_right (start.trans_lt back)
  apply clean.testedAt warm _ (prior.trans_le le_self_add) (speed.trans fin)
  have lower : (0:ℤ) ≤ (k:ℤ)*j.M.B := by positivity
  have upper : (k:ℤ)*j.M.B ≤ (j.s.Q:ℤ)*j.M.B :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast on.le) (by positivity)
  rw [add_mul]
  rcases near with rfl | ⟨u,rfl⟩
  · unfold Seventeen.baseAt
    rw [Set.mem_Icc,show j.A.M.B=j.M.B from rfl]
    omega
  unfold Gap15.near Seventeen.baseAt Ten.shift
  rw [Set.mem_Icc,show j.A.M.B=j.M.B from rfl]
  cases u <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega


/-- Data needed for an inward advance. The hypothesis on old
nonmembers is the conclusion of the paid clearance bound. -/
structure StripOn (j : Stage p d) (x : ℤ) (r : Rims j.s) (a b : Time) : Prop where
  safe : j.watchedRow x a b
  stay : Retained j.A x a b
  outside : ∀ k < j.s.Q, k < r.L ∨ r.R ≤ k → member j.A (Seventeen.baseAt j.A x k) a
  age : ∀ n, r.L ≤ n → n < r.R →
    Seventeen.young j.A (Seventeen.baseAt j.A x n) a b

/-- Discharge age, indexing and observation from the original history.
Only actual interior survival and durable flanks are required. -/
theorem secure (q : e.Urgent i v a b) (f : funded j.s)
    (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (shape : e.Lane r) (later : v+45490*j.s.high ≤ u)
    (room : purged j.A u ≤ t) (last : t ≤ v+60000000*j.s.high)
    (seen : e.planted r a t) (held : Chain.stays j e.y r (purged j.A u) t) :
    StripOn j e.y r (purged j.A u) t := by
  have start : v ≤ u := le_self_add.trans later
  refine ⟨watch q.hit q.room start last,
    q.ridge_held f shape.l shape.h shape.cover start last seen held,?_,?_⟩
  · have lo : a ≤ purged j.A u := le_self_add.trans
      (q.land.near.le.trans (q.land.drySide.le.trans (start.trans le_self_add)))
    exact fun k on out => (seen k ⟨on,out⟩ _ ⟨lo,room⟩).1
  intro k _ kr z c₀ c₁ other live
  have begin₀ : v+51190*j.s.high ≤ purged j.A u := by
    rw [show v+51190*j.s.high=v+45490*j.s.high+5700*j.s.high by ring]
    exact add_le_add_left later _
  exact (Nat.le_add_right _ _).trans_lt
    (q.after_clearance f init big (kr.trans_le r.inside)
      ⟨begin₀.trans c₀,c₁.trans last⟩ other live)

end Slow
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
