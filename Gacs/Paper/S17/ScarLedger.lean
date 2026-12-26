module

public import Gacs.Paper.S17.ScarMiddle
public import Gacs.Paper.S17.ScarReach
public import Gacs.Paper.S17.ObservedBand
public import Gacs.Paper.Gap15.EarlyStamp
public import Gacs.Paper.Gap15.QuietSlices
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

/-! §17.2(2) → §20.2. The endpoint search, including the earlier attribution window, stays in the same direct test. -/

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

open Seventeen.Locus
namespace RecoveryWindow
variable {e : j.RecoveryWindow}

/-- The spatial comparison of any two actual direct marks.
They need not share a projected lattice. -/
theorem cluster {y : ℤ} (one : hitAt j.s j.L j.h e.y e.a false x t)
    (two : hitAt j.s j.L j.h e.y e.a false y v) :
    |x-y| < 12*(j.s.B:ℤ) := by
  have l := Ten.in_I.mp one.1
  have r := Ten.in_I.mp two.1
  simp only [Bool.false_eq_true,ite_false] at l r
  exact (grouped j.r j.h e.guarded one two (by change |x-y| < 4*(j.s.next.B:ℤ);rw [abs_lt];omega)).1

namespace Urgent
variable (q : e.Urgent i v a b)
include q

/-- Every actual hit inside a nine-percent strip and the
pre-incident traceback interval participates in the same
15-pitch island. Even the late Purge readers are covered. -/
theorem record_hit (f : funded j.s) (on : k < j.s.Q)
    (dist : 100*|x-Nineteen.place j.s e.y k| ≤ 9*(j.s.next.B:ℤ))
    (early : b < t+Gap15.attribSpan j.s)
    (late : t ≤ v+60000000*j.s.high+3*j.s.high)
    (bad : j.h x t ∈ j.M.L.bad) :
    hitAt j.s j.L j.h e.y e.a false x t := by
  exact ⟨test_interior on dist,
    ⟨e.past f t (q.land.starts.trans_lt early),
     late.trans ((add_le_add_left q.room.le _).trans e.stop)⟩,bad⟩

/-- Only one of the two terminal pitch bands can have an
injury in the full earlier interval, including margins. -/
theorem older_end (f : funded j.s) :
    ∃ k < j.s.Q, deepPast j.s j.L j.h (Nineteen.place j.s e.y k) b := by
  by_contra! missing
  let k := j.s.Q-1
  have n := q.core.size
  have l := missing 0 (by omega)
  have r := missing k (by unfold k;omega)
  unfold deepPast at l r
  push Not at l r
  obtain ⟨x,g,t,d,h,z⟩ := l
  obtain ⟨y,m,u,n₀,c,w⟩ := r
  have time : b+3*j.s.high ≤ v+60000000*j.s.high+3*j.s.high :=
    add_le_add_left (q.land.drySide.le.trans le_self_add) _
  have short := cluster (q.record_hit f (k:=0) (by omega) g h (d.trans time) z)
    (q.record_hit f (k:=k) (by unfold k;omega) m c (n₀.trans time) w)
  have big : 500*(j.s.B:ℤ) ≤ (j.s.Q:ℤ)*j.s.B :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have pos : 0 < (j.s.B:ℤ) := by exact_mod_cast (limits j.s).2.1
  simp only [k,Nineteen.place] at g m
  rw [(limits j.s).1,Nat.cast_mul,abs_eq_max_neg] at g m
  rw [Nat.cast_sub (by omega : 1 ≤ j.s.Q),Nat.cast_one,sub_mul,one_mul] at m
  rw [Nat.cast_zero,zero_mul] at g
  rw [abs_lt] at short
  omega

/-- Early startup cannot yield the actual full row observed at b. -/
theorem late_start (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) : 300000000002*j.s.high < b := by
  obtain ⟨k,g,d⟩ := q.older_end f
  have ab : a ≤ b := le_self_add.trans q.land.near.le
  exact lt_of_not_ge (j.early_stamp init big (q.land.base b ⟨ab,le_rfl⟩).1.cohort g d)
end Urgent
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
