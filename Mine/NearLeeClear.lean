module

public import Mine.NearLeeEnd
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

/-! `NearEndCalm` with `EndClear` asked only of colonies whose centre is not on the far side of our end, or of a strike
that comes within five pitches of the left end of the 21 pitches behind the inner rim. For the other colonies only letters of
age zero remain. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x z o O : ℤ} {i m n k : ℕ} {a b c g s t u v w : Time} {r : Rims j.s}
namespace RecoveryWindow
variable {e : j.RecoveryWindow}

/-- The colony O covers our left end from outside: its centre is 301 or more pitches to the left of our row, and the
strike lies within 16 pitches of the inner rim. -/
def LeeLeft (e : j.RecoveryWindow) (r : Rims j.s) (O : ℤ) : Prop :=
  O+(center j.s+301)*j.s.B ≤ e.y ∧ e.y < O+(j.s.Q:ℤ)*j.s.B ∧
    ∀ z w, hitAt j.s j.L j.h e.y e.a false z w → e.y+((r.R:ℤ)-15)*j.s.B ≤ z

/-- The mirror statement for the right end. -/
def LeeRight (e : j.RecoveryWindow) (r : Rims j.s) (O : ℤ) : Prop :=
  e.y+(j.s.Q:ℤ)*j.s.B ≤ O+(center j.s-300)*j.s.B ∧ O < e.y+(j.s.Q:ℤ)*j.s.B ∧
    ∀ z w, hitAt j.s j.L j.h e.y e.a false z w → z < e.y+((r.L:ℤ)+15)*j.s.B

/-- `EndClear` for the colonies that are not of these two sorts. -/
def EndNear (e : j.RecoveryWindow) (r : Rims j.s) (a b : Time) : Prop :=
  ∀ t ∈ Set.Icc a b, ∀ n, r.L ≤ n → n < r.R → ∀ x, |x-Seventeen.baseAt j.A e.y n| ≤ 3*(j.s.B:ℤ) →
    member j.A x t →
    (Fifteen.baseAt j.A ⟨x,t⟩ < e.y → e.y < Fifteen.baseAt j.A ⟨x,t⟩+(j.s.Q:ℤ)*j.s.B → r.L ≤ 2 →
      ¬e.LeeLeft r (Fifteen.baseAt j.A ⟨x,t⟩) → ¬(r.L = 0 ∨ x < e.y)) ∧
    (e.y < Fifteen.baseAt j.A ⟨x,t⟩ → Fifteen.baseAt j.A ⟨x,t⟩ < e.y+(j.s.Q:ℤ)*j.s.B → j.s.Q ≤ r.R+2 →
      ¬e.LeeRight r (Fifteen.baseAt j.A ⟨x,t⟩) → ¬(r.R = j.s.Q ∨ e.y+(j.s.Q:ℤ)*j.s.B ≤ x))

/-- Letters of these colonies at and next to the opening have age zero only as members. -/
def EndFresh (e : j.RecoveryWindow) (r : Rims j.s) (a b : Time) : Prop :=
  ∀ O, ∀ u ∈ Set.Icc a b,
    (O < e.y → r.L ≤ 2 → e.LeeLeft r O →
      ∀ x ∈ Set.Ico (e.y+((r.R:ℤ)-22)*j.s.B) (e.y+((r.R:ℤ)+1)*j.s.B), j.freshFree O x u) ∧
    (e.y < O → j.s.Q ≤ r.R+2 → e.LeeRight r O →
      ∀ x ∈ Set.Ico (e.y+((r.L:ℤ)-1)*j.s.B) (e.y+((r.L:ℤ)+22)*j.s.B), j.freshFree O x u)

theorem Urgent.near_end_clear (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (short : r.length ≤ 21) (some' : 1 ≤ r.length) (cover : e.nearClear r)
    (first : v+35632*j.s.high ≤ s) (last : t ≤ v+60000000*j.s.high) (seen : e.planted r a t)
    (fresh : e.EndFresh r (v+30000*j.s.high) t) (rest : e.EndNear r s t) : j.EndClear e.y r s t := by
  intro u date n l h x near mem
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have size := q.core.size
  have len := r.le
  have ends := r.inside
  unfold Rims.length at some'
  have after : v+30000*j.s.high+5632*j.s.high ≤ u := by
    rw [add_assoc,←add_mul]
    exact (by norm_num : v+(30000+5632)*j.s.high = v+35632*j.s.high).le.trans (first.trans date.1)
  have warm : v+22*j.s.high ≤ v+30000*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have seen' : e.planted r a u := fun k o z y => seen k o z ⟨y.1,y.2.trans date.2⟩
  have own : belonging j.A (Fifteen.baseAt j.A ⟨x,u⟩) x u := ⟨rfl,mem⟩
  obtain ⟨one,two⟩ := rest u date n l h x near mem
  change |x-(e.y+(n:ℤ)*j.s.B)| ≤ _ at near
  rw [abs_le] at near
  have low : (r.L:ℤ)*j.s.B ≤ (n:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have high : ((n:ℤ)+1)*j.s.B ≤ (r.R:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  rw [add_mul] at high
  refine ⟨fun lt over edge at' => ?_,fun lt over edge at' => ?_⟩
  · by_cases lee : e.LeeLeft r (Fifteen.baseAt j.A ⟨x,u⟩)
    swap
    · exact one lt over edge lee at'
    have wide : (r.R:ℤ)*j.s.B ≤ 23*j.s.B := mul_le_mul_of_nonneg_right (by unfold Rims.length at short; omega) pos.le
    by_cases inside : x < e.y+(r.R:ℤ)*j.s.B
    · refine q.near_lee_left f init big short cover edge (by omega) lt lee.1 over seen' (date.2.trans last) lee.2.2
        warm after (fun y hy w hw => ((fresh _ w ⟨hw.1,hw.2.trans date.2⟩).1 lt edge lee) y hy) ?_ inside own
      have zero : 0 ≤ (r.L:ℤ)*j.s.B := by positivity
      rw [sub_mul]
      omega
    have deep : 100*(j.s.B:ℤ) ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
    have zero : 0 ≤ (r.R:ℤ)*j.s.B := by positivity
    have row : x ∈ Set.Ico e.y (e.y+(j.s.Q:ℤ)*j.M.B) := by
      change x ∈ Set.Ico e.y (e.y+(j.s.Q:ℤ)*j.s.B)
      exact ⟨by omega,by omega⟩
    have host := (q.near_named (x:=x) (t:=u) f (warm.trans (le_self_add.trans after)) (date.2.trans last)
      ⟨by omega,by rw [add_mul]; omega⟩ mem).2 own
    exact q.near_none f cover (date.2.trans last) seen' row (fun g₀ => inside g₀.2) u
      ⟨warm.trans (le_self_add.trans after),le_rfl⟩ ⟨host.1,fun g => lt.ne (host.2.symm.trans g)⟩
  by_cases lee : e.LeeRight r (Fifteen.baseAt j.A ⟨x,u⟩)
  swap
  · exact two lt over edge lee at'
  have wide : (j.s.Q:ℤ)*j.s.B ≤ ((r.L:ℤ)+23)*j.s.B :=
    mul_le_mul_of_nonneg_right (by unfold Rims.length at short; omega) pos.le
  rw [add_mul] at wide
  have top : (r.R:ℤ)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  by_cases inside : e.y+(r.L:ℤ)*j.s.B ≤ x
  · refine q.near_lee_right f init big short cover edge (by omega) lt lee.1 over seen' (date.2.trans last) lee.2.2
      warm after (fun y hy w hw => ((fresh _ w ⟨hw.1,hw.2.trans date.2⟩).2 lt edge lee) y hy) inside ?_ own
    rw [add_mul]
    omega
  have deep : 100*(j.s.B:ℤ) ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have row : x ∈ Set.Ico e.y (e.y+(j.s.Q:ℤ)*j.M.B) := by
    change x ∈ Set.Ico e.y (e.y+(j.s.Q:ℤ)*j.s.B)
    exact ⟨by omega,by omega⟩
  have host := (q.near_named (x:=x) (t:=u) f (warm.trans (le_self_add.trans after)) (date.2.trans last)
    ⟨by omega,by rw [add_mul]; omega⟩ mem).2 own
  exact q.near_none f cover (date.2.trans last) seen' row (fun g₀ => inside g₀.1) u
    ⟨warm.trans (le_self_add.trans after),le_rfl⟩ ⟨host.1,fun g => lt.ne' (host.2.symm.trans g)⟩
end RecoveryWindow
end
end Gacs.Paper.Frontier.Stage
