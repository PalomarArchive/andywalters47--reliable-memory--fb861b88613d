module

public import Cut22.CoreClip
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
/- Pad the comparison rim, leaving the real opening and strike untouched.
Based on CLAUDE_1 ShorePulse and FRESH back_left/right. -/
set_option maxHeartbeats 2500000 in
theorem Urgent.pulse_of_apart (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (left : e.Apart true) (right : e.Apart false) (short : r.length ≤ 21) (cover : e.nearClear r)
    (first : v+35632*j.s.high ≤ s) (last : T ≤ v+60000000*j.s.high) (seen : e.planted r a T)
    (history : e.CenterBandPast b) : e.EndPulse r s T := by
  intro u date n l h x near mem
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have size := q.core.size
  have ends := r.inside
  unfold Rims.length at short
  have day : u ∈ Set.Icc (v+22*j.s.high+6596*j.s.high) T := by
    refine ⟨?_,date.2⟩
    rw [add_assoc,←add_mul]
    exact ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans first).trans date.1
  have warm : v+22*j.s.high ≤ u := le_self_add.trans day.1
  have seen' : e.planted r a u := fun k o z y => seen k o z ⟨y.1,y.2.trans date.2⟩
  have own : belonging j.A (Fifteen.baseAt j.A ⟨x,u⟩) x u := ⟨rfl,mem⟩
  change |x-(e.y+(n:ℤ)*j.s.B)| ≤ _ at near
  rw [abs_le] at near
  have low : (r.L:ℤ)*j.s.B ≤ (n:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have high : ((n:ℤ)+1)*j.s.B ≤ (r.R:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have deep : 100*(j.s.B:ℤ) ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have zeroL : 0 ≤ (r.L:ℤ)*j.s.B := by positivity
  have zeroR : 0 ≤ (r.R:ℤ)*j.s.B := by positivity
  rw [add_mul] at high
  refine ⟨fun lt over edge _ _ _ _ _ => ?_,fun lt over edge _ _ _ _ _ => ?_⟩
  · have wide : (r.R:ℤ)*j.s.B ≤ 23*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
    by_cases inside : x < e.y+(r.R:ℤ)*j.s.B
    · let d : Rims j.s := ⟨0, max 22 r.R, by omega, by omega, by unfold delta; omega, by omega⟩
      have zero : d.L = 0 := rfl
      have high' : d.R = max 22 r.R := rfl
      have comp : (r.R:ℤ)*j.s.B ≤ (d.R:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
      have covers : e.nearClear d := fun k o e' => cover k o (by omega)
      have stands : e.planted d a T := by
        rintro k ⟨o,out⟩
        exact seen k ⟨o,by omega⟩
      have tight (k : ℕ) (on : k < j.s.Q) (strike : e.scar k) : d.R ≤ k+21 := by
        have low' : r.L ≤ k := le_of_not_gt fun co => cover k on (.inl co) strike
        by_cases hz : k = 0
        · subst k
          obtain ⟨y,u,hit,loc⟩ := strike
          have gap := left y u hit
          rw [Ten.in_I] at loc
          simp only [Nineteen.place,Nat.cast_zero,zero_mul,add_zero,ite_true] at loc gap
          omega
        omega
      exact q.back_left f init big covers zero (by omega) tight left lt over history last stands (by omega) (by omega) day own
    have row : x ∈ Set.Ico e.y (e.y+(j.s.Q:ℤ)*j.M.B) := by
      change x ∈ Set.Ico e.y (e.y+(j.s.Q:ℤ)*j.s.B)
      exact ⟨by omega,by omega⟩
    have host := (q.near_named (x:=x) (t:=u) f warm (date.2.trans last)
      ⟨by omega,by rw [add_mul]; omega⟩ mem).2 own
    exact q.near_none f cover (date.2.trans last) seen' row (fun g₀ => inside g₀.2) u
      ⟨warm,le_rfl⟩ ⟨host.1,fun g => lt.ne (host.2.symm.trans g)⟩
  have wide : (j.s.Q:ℤ)*j.s.B ≤ ((r.L:ℤ)+23)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  rw [add_mul] at wide
  have top : (r.R:ℤ)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  by_cases inside : e.y+(r.L:ℤ)*j.s.B ≤ x
  · have upto : x < e.y+((j.s.Q:ℤ)+3)*j.s.B := by rw [add_mul]; omega
    let d : Rims j.s := ⟨min (j.s.Q-22) r.L, j.s.Q, by omega, le_rfl, by unfold delta; omega, by omega⟩
    have top' : d.R = j.s.Q := rfl
    have low' : d.L = min (j.s.Q-22) r.L := rfl
    have comp : (d.L:ℤ)*j.s.B ≤ (r.L:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
    have covers : e.nearClear d := fun k o e' => cover k o (by omega)
    have stands : e.planted d a T := by
      rintro k ⟨o,out⟩
      exact seen k ⟨o,by omega⟩
    have tight (k : ℕ) (on : k < j.s.Q) (strike : e.scar k) : k < d.L+21 := by
      have high' : k < r.R := lt_of_not_ge fun co => cover k on (.inr co) strike
      by_cases hz : k+1 = j.s.Q
      · obtain ⟨y,u,hit,loc⟩ := strike
        have gap := right y u hit
        rw [Ten.in_I] at loc
        have rel : (j.s.Q:ℤ)*j.s.B = (k:ℤ)*j.s.B + j.s.B := by rw [←hz]; push_cast; ring
        simp only [Nineteen.place,ite_true,rel,Bool.false_eq_true,ite_false] at loc gap
        omega
      omega
    exact q.back_right f init big covers top' (by omega) tight right lt over history last stands (by omega) upto day own
  have row : x ∈ Set.Ico e.y (e.y+(j.s.Q:ℤ)*j.M.B) := by
    change x ∈ Set.Ico e.y (e.y+(j.s.Q:ℤ)*j.s.B)
    exact ⟨by omega,by omega⟩
  have host := (q.near_named (x:=x) (t:=u) f warm (date.2.trans last)
    ⟨by omega,by rw [add_mul]; omega⟩ mem).2 own
  exact q.near_none f cover (date.2.trans last) seen' row (fun g₀ => inside g₀.1) u
    ⟨warm,le_rfl⟩ ⟨host.1,fun g => lt.ne' (host.2.symm.trans g)⟩
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15 Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false

/-- An EndPulse debt remains only for strikes within 3.9 pitches of an end. -/
def DirectBrink : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → nearTipL e → ¬e.lit v →
      brink e → ∃ r' : Rims j.s, e.Verge r' ∧ ∃ n < 1000, e.Still r' a v n ∧
        (¬(e.Apart true ∧ e.Apart false) → e.EndPulse r' (slot j v n+3700*j.s.high) (slot j v (n+1)+3700*j.s.high)) ∧
        ¬j.RimLate e.y (slot j v n+3700*j.s.high) (slot j v (n+1)+3700*j.s.high)

theorem bare_of_direct (clip : ClipClear) (direct : DirectBrink) : BareBrink := by
  intro g j init e req i v a b r rem tip dark near
  obtain ⟨r',verge,n,small,quiet,pulse,late⟩ := direct g j init e req rem tip dark near
  refine ⟨r',verge,n,small,quiet,?_,late⟩
  by_cases h : e.Apart true ∧ e.Apart false
  swap
  · exact pulse h
  have q := rem.toUrgent
  have f := Stage.paid (Assembly.receiver.room g) j
  have big := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  apply q.pulse_of_apart f init big h.1 h.2 verge.short verge.clear _ _ quiet.outside (q.center_past f big clip)
  · unfold Stage.RecoveryWindow.slot
    exact ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans le_self_add).trans le_self_add
  refine (add_le_add_left (slot_mono j v (show n+1 ≤ 1000 by omega)) _).trans ?_
  unfold Stage.RecoveryWindow.slot
  rw [show v+45490*j.s.high+((1000:ℕ):Time)*(54475*j.s.high)+3700*j.s.high = v+54524190*j.s.high by push_cast; ring]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

theorem direct_to_tip (clip : ClipClear) (work : LateSnap) (tight : DirectBrink)
    (reach : ReachWithoutCore) (fresh : FreshEnds) : TipOrLate :=
  clip_to_tip clip work (bare_of_direct clip tight) reach fresh
end
end Gacs.Paper.Frontier.GTargets
