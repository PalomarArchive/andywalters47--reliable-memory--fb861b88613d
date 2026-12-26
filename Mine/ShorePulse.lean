module

public import Mine.ShoreTip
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

/-! `EndNear` for strikes wholly in the last 21 pitches, reduced again: colonies in `FlankLeft`, `FlankRight`,
`SlimLeft` and `SlimRight` are excluded, and the clause below is asked only of what then is left. -/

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

/-- `EndHeart` for the colonies in none of `FlankLeft`, `FlankRight`, `SlimLeft` and `SlimRight`. -/
def EndPulse (e : j.RecoveryWindow) (r : Rims j.s) (a b : Time) : Prop :=
  ∀ t ∈ Set.Icc a b, ∀ n, r.L ≤ n → n < r.R → ∀ x, |x-Seventeen.baseAt j.A e.y n| ≤ 3*(j.s.B:ℤ) →
    member j.A x t →
    (Fifteen.baseAt j.A ⟨x,t⟩ < e.y → e.y < Fifteen.baseAt j.A ⟨x,t⟩+(j.s.Q:ℤ)*j.s.B → r.L ≤ 2 →
      ¬e.LeeLeft r (Fifteen.baseAt j.A ⟨x,t⟩) → ¬e.ClearLeft (Fifteen.baseAt j.A ⟨x,t⟩) →
        ¬e.FlankLeft r (Fifteen.baseAt j.A ⟨x,t⟩) → ¬e.SlimLeft r (Fifteen.baseAt j.A ⟨x,t⟩) →
        ¬(r.L = 0 ∨ x < e.y)) ∧
    (e.y < Fifteen.baseAt j.A ⟨x,t⟩ → Fifteen.baseAt j.A ⟨x,t⟩ < e.y+(j.s.Q:ℤ)*j.s.B → j.s.Q ≤ r.R+2 →
      ¬e.LeeRight r (Fifteen.baseAt j.A ⟨x,t⟩) → ¬e.ClearRight (Fifteen.baseAt j.A ⟨x,t⟩) →
        ¬e.FlankRight r (Fifteen.baseAt j.A ⟨x,t⟩) → ¬e.SlimRight r (Fifteen.baseAt j.A ⟨x,t⟩) →
        ¬(r.R = j.s.Q ∨ e.y+(j.s.Q:ℤ)*j.s.B ≤ x))

theorem EndHeart.pulse (h : e.EndHeart r a b) : e.EndPulse r a b := fun t ht n l k x near mem =>
  ⟨fun one two three lee clear _ _ => (h t ht n l k x near mem).1 one two three lee clear,
    fun one two three lee clear _ _ => (h t ht n l k x near mem).2 one two three lee clear⟩

theorem Urgent.heart_of_pulse (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (hit : ∃ k < j.s.Q, e.scar k) (short : r.length ≤ 21) (cover : e.nearClear r)
    (first : v+35632*j.s.high ≤ s) (last : T ≤ v+60000000*j.s.high) (seen : e.planted r a T)
    (rest : e.EndPulse r s T) : e.EndHeart r s T := by
  intro u date n l h x near mem
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have size := q.core.size
  have ends := r.inside
  obtain ⟨k,on,struck⟩ := hit
  have zone : r.L ≤ k ∧ k < r.R := by
    by_contra out
    exact cover k on (by omega) struck
  unfold Rims.length at short
  have day : u ∈ Set.Icc (v+22*j.s.high+6596*j.s.high) T := by
    refine ⟨?_,date.2⟩
    rw [add_assoc,←add_mul]
    exact ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans first).trans date.1
  have warm : v+22*j.s.high ≤ u := le_self_add.trans day.1
  have seen' : e.planted r a u := fun k o z y => seen k o z ⟨y.1,y.2.trans date.2⟩
  have own : belonging j.A (Fifteen.baseAt j.A ⟨x,u⟩) x u := ⟨rfl,mem⟩
  obtain ⟨one,two⟩ := rest u date n l h x near mem
  change |x-(e.y+(n:ℤ)*j.s.B)| ≤ _ at near
  rw [abs_le] at near
  have low : (r.L:ℤ)*j.s.B ≤ (n:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have high : ((n:ℤ)+1)*j.s.B ≤ (r.R:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have deep : 100*(j.s.B:ℤ) ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have zeroL : 0 ≤ (r.L:ℤ)*j.s.B := by positivity
  have zeroR : 0 ≤ (r.R:ℤ)*j.s.B := by positivity
  rw [add_mul] at high
  refine ⟨fun lt over edge lee clear at' => ?_,fun lt over edge lee clear at' => ?_⟩
  · have wide : (r.R:ℤ)*j.s.B ≤ 23*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
    by_cases inside : x < e.y+(r.R:ℤ)*j.s.B
    · by_cases thin : e.SlimLeft r (Fifteen.baseAt j.A ⟨x,u⟩)
      · exact q.slim_left_none f cover (by omega) (by omega) lt thin last seen (by omega) inside day own
      by_cases safe : e.FlankLeft r (Fifteen.baseAt j.A ⟨x,u⟩)
      swap
      · exact one lt over edge lee clear safe thin at'
      have small : r.R ≤ 17 := by
        by_contra large
        refine clear ⟨fun z w hit => ?_,.inr safe.1⟩
        have h := safe.2 z w hit
        have : 180*(j.s.B:ℤ) ≤ 10*(r.R:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
        rw [sub_mul] at h
        simp only [ite_true]
        omega
      exact q.flank_left_none f init big cover (by omega) small lt safe last seen (by omega) inside day own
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
    by_cases thin : e.SlimRight r (Fifteen.baseAt j.A ⟨x,u⟩)
    · exact q.slim_right_none f cover (by omega) (by omega) lt thin last seen inside upto day own
    by_cases safe : e.FlankRight r (Fifteen.baseAt j.A ⟨x,u⟩)
    swap
    · exact two lt over edge lee clear safe thin at'
    have small : j.s.Q ≤ r.L+17 := by
      by_contra large
      refine clear ⟨fun z w hit => ?_,.inr safe.1⟩
      have h := safe.2 z w hit
      have : (10*(r.L:ℤ)+180)*(j.s.B:ℤ) ≤ 10*(j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
      rw [add_mul,mul_assoc] at h this
      rw [mul_assoc 10 (j.s.Q:ℤ)] at this
      simp only [Bool.false_eq_true,ite_false]
      omega
    exact q.flank_right_none f init big cover (by omega) small lt safe last seen over inside upto day own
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

/-- `NearBrinkHeart` with `EndHeart` asked only of colonies in `EndPulse`. -/
def NearBrinkPulse : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → nearTipL e → ¬e.lit v →
      brink e → ∃ r' : Rims j.s, e.Verge r' ∧ ∃ n < 1000, e.Still r' a v n ∧
        e.EndPulse r' (slot j v n+3700*j.s.high) (slot j v (n+1)+3700*j.s.high) ∧
        ¬j.RimLate e.y (slot j v n+3700*j.s.high) (slot j v (n+1)+3700*j.s.high) ∧
        j.EndFollow e.y r' (purged j.A (slot j v n)) (j.warmEnd (slot j v n) r')

theorem near_heart_of_pulse (h : NearBrinkPulse) : NearBrinkHeart := by
  intro g j init e req i v a b r rem tip dark near
  obtain ⟨r',shape,n,idx,still,heart,rest⟩ := h g j init e req rem tip dark near
  refine ⟨r',shape,n,idx,still,?_,rest⟩
  refine rem.toUrgent.heart_of_pulse (Stage.paid (Assembly.receiver.room g) j) init
    (le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)) rem.hitSite shape.short shape.clear
    ?_ ?_ still.outside heart
  · unfold Stage.RecoveryWindow.slot
    rw [add_assoc,add_assoc]
    exact add_le_add_right ((mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans le_self_add) _
  refine (add_le_add_left (slot_mono j v (show n+1 ≤ 1000 by omega)) _).trans ?_
  unfold Stage.RecoveryWindow.slot
  rw [show v+45490*j.s.high+((1000:ℕ):Time)*(54475*j.s.high)+3700*j.s.high = v+54524190*j.s.high by push_cast; ring]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

/-- `NearBrinkPulse` asks no more than `NearBrinkHeart`. -/
theorem near_pulse_of_heart (h : NearBrinkHeart) : NearBrinkPulse := by
  intro g j init e req i v a b r rem tip dark near
  obtain ⟨r',shape,n,idx,still,close,rest⟩ := h g j init e req rem tip dark near
  exact ⟨r',shape,n,idx,still,close.pulse,rest⟩

/-- `actual_of_heart` with `EndHeart` asked only of the colonies in `EndPulse`. -/
theorem actual_of_pulse (work : BayTied) (duel : EndDuel) (tight : NearBrinkPulse) (reach : NearReachCore)
    (c : NearGaps) (d : NearEndSeams) : actualOn ‹_› :=
  actual_of_heart work duel (near_heart_of_pulse tight) reach c d
end
end Gacs.Paper.Frontier.GTargets
#print axioms Gacs.Paper.Frontier.GTargets.actual_of_pulse
#print axioms Gacs.Paper.Frontier.GTargets.near_pulse_of_heart
