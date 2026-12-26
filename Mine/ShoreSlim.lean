module

public import Mine.ShoreFlank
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

/-! A colony that starts so close outside our end that all its sites up to the inner rim fit in 21 pitches is gone after
6596 dwells, wherever the hits are: beyond its own end no letter of it can stand, so the pen is closed on both sides. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {a b s t u v w T : Time} {i k n m N : ℕ} {x O : ℤ}
  {r : Rims j.s}


/-- The colony O starts outside our left end, and from its first pitch to the inner rim are at most 21 pitches. -/
def SlimLeft (e : j.RecoveryWindow) (r : Rims j.s) (O : ℤ) : Prop := e.y+(r.R:ℤ)*j.s.B ≤ O+21*j.s.B

/-- The mirror statement for the right end. -/
def SlimRight (e : j.RecoveryWindow) (r : Rims j.s) (O : ℤ) : Prop :=
  O+((j.s.Q:ℤ)-1)*j.s.B < e.y+((r.L:ℤ)+21)*j.s.B

namespace Urgent
variable (q : e.Urgent i v a b)
include q

theorem slim_left_none (f : funded j.s) (cover : e.nearClear r) (some' : 1 ≤ r.R) (small : r.R ≤ 60) (low : O < e.y)
    (slim : e.SlimLeft r O) (last : T ≤ v+60000000*j.s.high) (seen : e.planted r a T) (from' : e.y-3*(j.s.B:ℤ) ≤ x) (hi : x < e.y+(r.R:ℤ)*j.s.B)
    (ht : t ∈ Set.Icc (v+22*j.s.high+6596*j.s.high) T) : ¬belonging j.A O x t := by
  intro mem
  have size := q.core.size
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  unfold SlimLeft at slim
  have one₀ : 1*(j.s.B:ℤ) ≤ (r.R:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have wideQ : ((r.R:ℤ)+30)*(j.s.B:ℤ) ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  rw [add_mul] at wideQ
  have some₁ : (0:ℤ) < j.s.Q := by omega
  have host : hosted j.A O x t := by
    refine (q.near_named f (le_self_add.trans ht.1) (ht.2.trans last) ?_ mem.2).2 mem
    change x ∈ Set.Icc (e.y-40*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+40)*j.s.B)
    rw [Set.mem_Icc,add_mul]
    omega
  have lo : O ≤ x := by
    have eq : x-index (atCell j.A ⟨x,t⟩).toHead*j.s.B = O := host.2
    have : 0 ≤ index (atCell j.A ⟨x,t⟩).toHead := Int.emod_nonneg _ some₁.ne'
    have := mul_nonneg this pos.le
    omega
  have pen := q.range_pen (O:=O) (T:=T) f false (lo:=O) (hi:=e.y+(r.R:ℤ)*j.s.B) (b':=T) (by omega)
    (by rw [add_mul]; omega) (by omega) last
    (by
      intro y loc off u _ host
      have step : Gap15.near j.A y false = y-j.s.B := rfl
      generalize Gap15.near j.A y false = Y at *
      rw [Set.mem_Ico] at loc off
      have eq : Y-index (atCell j.A ⟨Y,u⟩).toHead*j.s.B = O := host.2
      have : 0 ≤ index (atCell j.A ⟨Y,u⟩).toHead := Int.emod_nonneg _ some₁.ne'
      have := mul_nonneg this pos.le
      omega)
    (by
      intro y hy u h stuck
      have eq : y-index (atCell j.A ⟨y,u⟩).toHead*j.s.B = O := h.2
      have top : index (atCell j.A ⟨y,u⟩).toHead = (j.s.Q:ℤ)-1 := stuck
      rw [top,sub_mul,one_mul] at eq
      have := hy.2
      omega)
    le_rfl
    (by
      intro y loc off u hu host
      have step : Gap15.near j.A y (!false) = y+j.s.B := rfl
      generalize Gap15.near j.A y (!false) = Y at *
      rw [Set.mem_Ico] at loc off
      exfalso
      refine q.near_none f cover last seen ⟨by omega,?_⟩ ?_ u hu ⟨host.1,fun g => low.ne (host.2.symm.trans g)⟩
      · change Y < e.y+(j.s.Q:ℤ)*j.s.B
        omega
      intro g₀
      have : Y < e.y+(r.R:ℤ)*j.s.B := g₀.2
      omega)
  exact pen.cleared (actualPurge j) ⟨lo,hi⟩ ht.1 ht.2 host (.inl mem.2)

/-- The mirror statement for the right end. -/
theorem slim_right_none (f : funded j.s) (cover : e.nearClear r) (some' : r.L < j.s.Q) (small : j.s.Q ≤ r.L+60)
    (high : e.y < O) (slim : e.SlimRight r O) (last : T ≤ v+60000000*j.s.high) (seen : e.planted r a T)
    (lo : e.y+(r.L:ℤ)*j.s.B ≤ x)
    (upto : x < e.y+((j.s.Q:ℤ)+3)*j.s.B) (ht : t ∈ Set.Icc (v+22*j.s.high+6596*j.s.high) T) : ¬belonging j.A O x t := by
  intro mem
  have size := q.core.size
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  unfold SlimRight at slim
  have someL : ((r.L:ℤ)+1)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have wideL : 30*(j.s.B:ℤ) ≤ (r.L:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  rw [add_mul] at someL upto
  rw [add_mul,sub_mul,one_mul] at slim
  have some₁ : (0:ℤ) < j.s.Q := by omega
  have host : hosted j.A O x t := by
    refine (q.near_named f (le_self_add.trans ht.1) (ht.2.trans last) ?_ mem.2).2 mem
    change x ∈ Set.Icc (e.y-40*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+40)*j.s.B)
    rw [Set.mem_Icc,add_mul]
    omega
  have hi : x < O+(j.s.Q:ℤ)*j.s.B-j.s.B+1 := by
    have eq : x-index (atCell j.A ⟨x,t⟩).toHead*j.s.B = O := host.2
    have : index (atCell j.A ⟨x,t⟩).toHead < (j.s.Q:ℤ) := Int.emod_lt_of_pos _ some₁
    have : (index (atCell j.A ⟨x,t⟩).toHead+1)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
    rw [add_mul] at this
    omega
  have pen := q.range_pen (O:=O) (T:=T) f true (lo:=e.y+(r.L:ℤ)*j.s.B) (hi:=O+(j.s.Q:ℤ)*j.s.B-j.s.B+1) (b':=T) (by omega)
    (by rw [add_mul]; omega) (by omega) last
    (by
      intro y loc off u _ host
      have step : Gap15.near j.A y true = y+j.s.B := rfl
      generalize Gap15.near j.A y true = Y at *
      rw [Set.mem_Ico] at loc off
      have eq : Y-index (atCell j.A ⟨Y,u⟩).toHead*j.s.B = O := host.2
      have : index (atCell j.A ⟨Y,u⟩).toHead < (j.s.Q:ℤ) := Int.emod_lt_of_pos _ some₁
      have : (index (atCell j.A ⟨Y,u⟩).toHead+1)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
      rw [add_mul] at this
      omega)
    (by
      intro y hy u h stuck
      have eq : y-index (atCell j.A ⟨y,u⟩).toHead*j.s.B = O := h.2
      have zero : index (atCell j.A ⟨y,u⟩).toHead = 0 := stuck
      rw [zero,zero_mul,sub_zero] at eq
      have := hy.1
      omega)
    le_rfl
    (by
      intro y loc off u hu host
      have step : Gap15.near j.A y (!true) = y-j.s.B := rfl
      generalize Gap15.near j.A y (!true) = Y at *
      rw [Set.mem_Ico] at loc off
      exfalso
      refine q.near_none f cover last seen ⟨by omega,?_⟩ ?_ u hu ⟨host.1,fun g => high.ne' (host.2.symm.trans g)⟩
      · change Y < e.y+(j.s.Q:ℤ)*j.s.B
        omega
      intro g₀
      have : e.y+(r.L:ℤ)*j.s.B ≤ Y := g₀.1
      omega)
  exact pen.cleared (actualPurge j) ⟨lo,hi⟩ ht.1 ht.2 host (.inl mem.2)
end Urgent
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.slim_left_none
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.slim_right_none
