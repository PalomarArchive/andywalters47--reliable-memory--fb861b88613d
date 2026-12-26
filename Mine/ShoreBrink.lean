module

public import Mine.ShoreStump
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

/-! `EndNear` for strikes wholly in the last 21 pitches, asked of fewer colonies. If every hit keeps 3.9 pitches from the
end, only colonies whose centre is close to that end remain. -/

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

/-- The hits keep 3.9 pitches from the left end, and the centre of O is 157 or more pitches outside it or 22 inside. -/
def ClearLeft (e : j.RecoveryWindow) (O : ℤ) : Prop :=
  e.Apart true ∧ (O+(center j.s+157)*j.s.B ≤ e.y ∨ e.y ≤ O+(center j.s-22)*j.s.B)

/-- The mirror statement for the right end. -/
def ClearRight (e : j.RecoveryWindow) (O : ℤ) : Prop :=
  e.Apart false ∧ (e.y+(j.s.Q:ℤ)*j.s.B ≤ O+(center j.s-156)*j.s.B ∨
    O+(center j.s+22)*j.s.B ≤ e.y+((j.s.Q:ℤ)-1)*j.s.B)

/-- `EndNear` for the colonies that are neither in `ClearLeft` nor in `ClearRight`. -/
def EndHeart (e : j.RecoveryWindow) (r : Rims j.s) (a b : Time) : Prop :=
  ∀ t ∈ Set.Icc a b, ∀ n, r.L ≤ n → n < r.R → ∀ x, |x-Seventeen.baseAt j.A e.y n| ≤ 3*(j.s.B:ℤ) →
    member j.A x t →
    (Fifteen.baseAt j.A ⟨x,t⟩ < e.y → e.y < Fifteen.baseAt j.A ⟨x,t⟩+(j.s.Q:ℤ)*j.s.B → r.L ≤ 2 →
      ¬e.LeeLeft r (Fifteen.baseAt j.A ⟨x,t⟩) → ¬e.ClearLeft (Fifteen.baseAt j.A ⟨x,t⟩) → ¬(r.L = 0 ∨ x < e.y)) ∧
    (e.y < Fifteen.baseAt j.A ⟨x,t⟩ → Fifteen.baseAt j.A ⟨x,t⟩ < e.y+(j.s.Q:ℤ)*j.s.B → j.s.Q ≤ r.R+2 →
      ¬e.LeeRight r (Fifteen.baseAt j.A ⟨x,t⟩) → ¬e.ClearRight (Fifteen.baseAt j.A ⟨x,t⟩) →
        ¬(r.R = j.s.Q ∨ e.y+(j.s.Q:ℤ)*j.s.B ≤ x))

theorem EndNear.heart (h : e.EndNear r a b) : e.EndHeart r a b := fun t ht n l k x near mem =>
  ⟨fun one two three lee _ => (h t ht n l k x near mem).1 one two three lee,
    fun one two three lee _ => (h t ht n l k x near mem).2 one two three lee⟩

/-- Then the end pitch itself is unstruck. -/
theorem Apart.first (h : e.Apart true) : ¬e.scar 0 := by
  rintro ⟨y,u,at',loc⟩
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have far := h y u at'
  rw [Ten.in_I] at loc
  unfold Nineteen.place at loc
  simp only [ite_true,Nat.cast_zero,zero_mul,add_zero] at loc far
  omega

/-- The mirror statement: the last pitch is unstruck. -/
theorem Apart.final (h : e.Apart false) (some' : 1 ≤ j.s.Q) : ¬e.scar (j.s.Q-1) := by
  rintro ⟨y,u,at',loc⟩
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have far := h y u at'
  rw [Ten.in_I] at loc
  unfold Nineteen.place at loc
  rw [Nat.cast_sub some',Nat.cast_one,sub_mul,one_mul] at loc
  simp only [ite_true,Bool.false_eq_true,ite_false] at loc far
  omega

theorem Urgent.near_of_heart (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (hit : ∃ k < j.s.Q, e.scar k) (short : r.length ≤ 21) (cover : e.nearClear r)
    (first : v+35632*j.s.high ≤ s) (last : T ≤ v+60000000*j.s.high) (seen : e.planted r a T)
    (rest : e.EndHeart r s T) : e.EndNear r s T := by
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
  refine ⟨fun lt over edge lee at' => ?_,fun lt over edge lee at' => ?_⟩
  · by_cases safe : e.ClearLeft (Fifteen.baseAt j.A ⟨x,u⟩)
    swap
    · exact one lt over edge lee safe at'
    have wide : (r.R:ℤ)*j.s.B ≤ 23*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
    have start := safe.1.first
    have k₀ : k ≠ 0 := fun g => start (g ▸ struck)
    by_cases inside : x < e.y+(r.R:ℤ)*j.s.B
    · exact q.brim_left_none f init big cover (N:=max 1 r.L) (le_max_left _ _) (le_max_right _ _)
        (max_lt (by omega) (by omega)) (by omega) (by omega)
        (fun m small => by
          by_cases m₀ : m = 0
          · exact m₀ ▸ start
          exact cover m (by omega) (by omega))
        safe.1 lt over safe.2 last seen (by omega) inside day own
    have row : x ∈ Set.Ico e.y (e.y+(j.s.Q:ℤ)*j.M.B) := by
      change x ∈ Set.Ico e.y (e.y+(j.s.Q:ℤ)*j.s.B)
      exact ⟨by omega,by omega⟩
    have host := (q.near_named (x:=x) (t:=u) f warm (date.2.trans last)
      ⟨by omega,by rw [add_mul]; omega⟩ mem).2 own
    exact q.near_none f cover (date.2.trans last) seen' row (fun g₀ => inside g₀.2) u
      ⟨warm,le_rfl⟩ ⟨host.1,fun g => lt.ne (host.2.symm.trans g)⟩
  by_cases safe : e.ClearRight (Fifteen.baseAt j.A ⟨x,u⟩)
  swap
  · exact two lt over edge lee safe at'
  have wide : (j.s.Q:ℤ)*j.s.B ≤ ((r.L:ℤ)+23)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  rw [add_mul] at wide
  have top : (r.R:ℤ)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have start := safe.1.final (by omega)
  have k₀ : k ≠ j.s.Q-1 := fun g => start (g ▸ struck)
  by_cases inside : e.y+(r.L:ℤ)*j.s.B ≤ x
  · exact q.brim_right_none f init big cover (N:=min (j.s.Q-1) r.R) (by omega) (min_le_right _ _)
      (lt_min (by omega) (by omega)) (by omega) (by omega)
      (fun m small large => by
        by_cases m₀ : m = j.s.Q-1
        · exact m₀ ▸ start
        exact cover m small (by omega))
      safe.1 lt over safe.2 last seen inside (by rw [add_mul]; omega) day own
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

/-- `NearBrinkArm` with `EndNear` asked only of colonies in `EndHeart`. -/
def NearBrinkHeart : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → nearTipL e → ¬e.lit v →
      brink e → ∃ r' : Rims j.s, e.Verge r' ∧ ∃ n < 1000, e.Still r' a v n ∧
        e.EndHeart r' (slot j v n+3700*j.s.high) (slot j v (n+1)+3700*j.s.high) ∧
        ¬j.RimLate e.y (slot j v n+3700*j.s.high) (slot j v (n+1)+3700*j.s.high) ∧
        j.EndFollow e.y r' (purged j.A (slot j v n)) (j.warmEnd (slot j v n) r')

theorem near_arm_of_heart (h : NearBrinkHeart) : NearBrinkArm := by
  intro g j init e req i v a b r rem tip dark near
  obtain ⟨r',shape,n,idx,still,heart,rest⟩ := h g j init e req rem tip dark near
  refine ⟨r',shape,n,idx,still,?_,rest⟩
  refine rem.toUrgent.near_of_heart (Stage.paid (Assembly.receiver.room g) j) init
    (le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)) rem.hitSite shape.short shape.clear
    ?_ ?_ still.outside heart
  · unfold Stage.RecoveryWindow.slot
    rw [add_assoc,add_assoc]
    exact add_le_add_right ((mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans le_self_add) _
  refine (add_le_add_left (slot_mono j v (show n+1 ≤ 1000 by omega)) _).trans ?_
  unfold Stage.RecoveryWindow.slot
  rw [show v+45490*j.s.high+((1000:ℕ):Time)*(54475*j.s.high)+3700*j.s.high = v+54524190*j.s.high by push_cast; ring]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

/-- `NearBrinkHeart` asks no more than `NearBrinkArm`. -/
theorem near_heart_of_arm (h : NearBrinkArm) : NearBrinkHeart := by
  intro g j init e req i v a b r rem tip dark near
  obtain ⟨r',shape,n,idx,still,close,rest⟩ := h g j init e req rem tip dark near
  exact ⟨r',shape,n,idx,still,close.heart,rest⟩

/-- `actual_of_core` with `EndNear` asked only of the colonies in `EndHeart`. -/
theorem actual_of_heart (work : BayTied) (duel : EndDuel) (tight : NearBrinkHeart) (reach : NearReachCore)
    (c : NearGaps) (d : NearEndSeams) : actualOn ‹_› :=
  actual_of_core work duel (near_arm_of_heart tight) reach c d
end
end Gacs.Paper.Frontier.GTargets
#print axioms Gacs.Paper.Frontier.GTargets.actual_of_heart
#print axioms Gacs.Paper.Frontier.GTargets.near_heart_of_arm
