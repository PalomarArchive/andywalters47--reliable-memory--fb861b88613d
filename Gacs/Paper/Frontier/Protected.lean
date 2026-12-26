module

public import Gacs.Paper.Frontier.Lane
public import Gacs.Paper.Frontier.Column
public import Gacs.Paper.S17.RearPin

/-! G → §20.2 lower clock. Use a single undamaged column between an early and a late reading of one work period. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

namespace Stage
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {r t u v : Time}

namespace Closed
variable (e : j.Closed)

def beginWatch := e.u + 4*j.M.P.upper
def settled := j.pinTime e.beginWatch Twelve.reach

def ray (side dir : Bool) (i : ℕ) :=
  Ten.shift (e.lane side) dir (i*j.M.B)

theorem ray_zero (side dir : Bool) : e.ray side dir 0 = e.lane side := by
  cases dir <;> simp [ray,Ten.shift]

theorem ray_next (side dir : Bool) (i : ℕ) :
    Gap15.near j.A (e.ray side dir i) dir = e.ray side dir (i+1) := by
  change Ten.shift _ dir j.M.B = _
  cases dir <;> simp [ray,Ten.shift,add_mul] <;> ring

theorem ray_bounds (side dir : Bool) (i : ℕ) (k : i < Twelve.reach) :
    e.lane side - 63*j.s.B ≤ e.ray side dir i ∧ e.ray side dir i ≤ e.lane side + 63*j.s.B := by
  have lim : (i:ℤ)*j.s.B ≤ 63*j.s.B :=
    mul_le_mul_of_nonneg_right (by unfold Twelve.reach delta at k; omega) (by positivity)
  have scale : j.M.B = j.s.B := rfl
  unfold ray Ten.shift
  rw [scale]
  have nn : 0 ≤ (i:ℤ)*j.s.B := by positivity
  split <;> omega

def reading (side : Bool) (b : Time) := (j.A.F (j.h (e.lane side) b)).age.val

/-- The first date with a target reading in the final Q ages.
Only the segment ending here matters for the lower bound. -/
def toLate (side : Bool) (b : Time) :=
  e.settled < b ∧ b + 3*j.M.P.upper ≤ e.v ∧
    j.s.U ≤ e.reading side b + j.s.Q ∧
      ∀ t, e.settled ≤ t → t < b → e.reading side t + j.s.Q < j.s.U

def support (side : Bool) (b : Time) :=
  ∀ dir i, i < Twelve.reach → ∀ t ∈ Set.Icc e.beginWatch b, member j.A (e.ray side dir i) t

def linked (side : Bool) (b : Time) :=
  ∀ dir i, i < Twelve.reach → ∀ t ∈ Set.Icc e.beginWatch b,
    Gap15.neighborsAt j.A (e.ray side dir i) dir t

/-- The open spatial facts here are membership and pairing only.
Tests come from the clean strip selected above. A full Δ-step clearing
of every possible directed pulse leaves the chosen column thawed. -/
theorem thawed {side : Bool} {b : Time} (ok : e.free side) (bound : e.toLate side b)
    (life : e.support side b) (edge : e.linked side b) :
    MemberRun j.A (e.lane side) e.settled b ∧
      ∀ t ∈ Set.Ico e.settled b, (j.A.F (j.h (e.lane side) t)).frozen.val = 0 := by
  have hb : e.beginWatch ≤ e.settled := le_self_add
  have run (dir : Bool) (i : ℕ) (k : i < Twelve.reach) :
      MemberRun j.A (e.ray side dir i) e.beginWatch b := by
    obtain ⟨lo,hi⟩ := e.ray_bounds side dir i k
    exact ⟨j.ground,hb.trans bound.1.le,life dir i k,fun t w =>
      e.guarded ok lo hi w.1 ((add_le_add_left w.2 _).trans bound.2.1)⟩
  constructor
  · rw [←e.ray_zero side false]
    exact (run false 0 (by decide)).during hb bound.1.le le_rfl
  intro t at_t
  have cleared (dir : Bool) :
      ¬shortPin dir Twelve.reach (j.A.F (j.h (e.lane side) t)).frozen := by
    rw [←e.ray_zero side dir]
    exact j.rear_empty (e.ray side dir) at_t.1
      (fun i k => (run dir i k).during le_rfl (hb.trans at_t.1) at_t.2.le)
      (fun i _ => e.ray_next side dir i)
      (fun i k w l => edge dir i k w ⟨l.1,l.2.trans at_t.2.le⟩)
  exact Stage.thaw (cleared false) (cleared true)

/-- Supply only observations about the physical strip. We find the
terminal switch, derive the clearing budget and construct the full
lower clock witness, including all links and their timer costs. -/
theorem fast
    (early : ∀ side, e.free side → e.reading side e.settled ≤ j.s.Q)
    (late : ∀ side, e.free side → ∃ b, e.settled ≤ b ∧
      b+3*j.M.P.upper ≤ e.v ∧ j.s.U ≤ e.reading side b + j.s.Q)
    (live : ∀ side, e.free side → ∀ b, e.toLate side b → e.support side b)
    (edges : ∀ side, e.free side → ∀ b, e.toLate side b → e.linked side b) :
    Nonempty (Fast j.r j.h j.c j.M e.u e.v) := by
  obtain ⟨side,ok⟩ := e.either_free
  have small := early side ok
  obtain ⟨b,b₀,b₁,large⟩ := late side ok
  have small' : e.reading side e.settled + j.s.Q < j.s.U := by
    have q := (stages j.s).1
    unfold Level.U
    omega
  let P := fun z => (j.A.F z).age.val + j.s.Q < j.s.U
  obtain ⟨t,l,u,sw,high,earlier⟩ := Seventeen.firstExit (P:=P) (x:=e.lane side)
    j.ground.regular.right j.ground.regular.finite b₀ small' (not_lt.mpr large)
  have stop : e.toLate side t :=
    ⟨l,(add_le_add_left u _).trans b₁,le_of_not_gt high,earlier⟩
  obtain ⟨members,pins⟩ := e.thawed ok stop (live side ok t stop) (edges side ok t stop)
  have ahead : e.u ≤ e.settled := (show e.u ≤ e.beginWatch from le_self_add).trans le_self_add
  exact duration ahead (le_self_add.trans stop.2.1) members pins sw small stop.2.2.1

end Closed
end Stage
end
end Gacs.Paper.Frontier
