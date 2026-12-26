module

public import Mine.TracesStill
public import Mine.TracesClear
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

/-! What is known of the row right after the strike. Every pitch is tested from 23 dwells on. A pitch is `sore` if a
strike lies in the test window of it or of one of its two neighbours; the sore pitches span at most 20. A pitch which is
not sore never holds an over-age foreign cell, from the end of the landing on. -/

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
variable {p : Design} {d : ℝ} (j : Stage p d) {x y : ℤ} {i m n k l : ℕ} {a b t u v w : Time}

/-- No strike in the test window of the site or of a neighbour. -/
def Mild (y : ℤ) (a b : Time) : Prop :=
  ∀ z, 10*y-41*(j.s.B:ℤ) ≤ 10*z → 10*z < 10*y+51*(j.s.B:ℤ) → ∀ t, a < t+5*j.s.high → t ≤ b+3*j.s.high →
    j.h z t ∉ j.L.L.bad

theorem Mild.test (q : j.Mild y a b) (ready : 2*j.s.high ≤ a) (side : |x-y| ≤ (j.s.B:ℤ))
    (old : a < u+j.s.high) (now : u ≤ b) :
    Fifteen.tested j.A ⟨x,u⟩ ∧ Fourteen.guard j.M j.h x u true := by
  have g : Fourteen.guard j.M j.h x u true := by
    apply Fourteen.cover
    rintro t l e ⟨z,w,k⟩
    change z ∈ Ten.I j.s.B x true at w
    rw [Ten.in_I] at w
    simp only [ite_true] at w
    rw [abs_le] at side
    refine q z (by omega) (by omega) t ?_ (e.trans (add_le_add_left now _)) k
    change u < t+4*j.s.high at l
    calc a < u+j.s.high := old
         _ < t+4*j.s.high+j.s.high := add_lt_add_left l _
         _ = _ := by ring
  have long : j.M.P.upper < u := by
    change j.s.high < u
    rw [two_mul] at ready
    exact lt_of_add_lt_add_right (ready.trans_lt old)
  exact ⟨⟨fun _ small => (long.not_ge small).elim,fun _ => g⟩,g⟩

theorem Mild.column (q : j.Mild y a b) (ready : 2*j.s.high ≤ a) : Locus.Column j.A y a b := by
  have l : j.s.high ≤ a := le_self_add.trans ((two_mul j.s.high).symm.le.trans ready)
  refine ⟨j.ground,rfl,rfl,rfl,l,?_,?_⟩
  · exact fun _ k _ => q.test j ready (by simp) (k.1.trans_le le_self_add) k.2
  intro dir u k v w f
  have side : |Gap15.near j.A y dir-y| ≤ (j.s.B:ℤ) := by
    change |Ten.shift y dir j.s.B-y| ≤ _
    cases dir <;> simp [Ten.shift,sub_eq_add_neg,add_right_comm]
  exact q.test j ready side (k.1.trans_lt f) (w.trans k.2)

theorem Mild.see (q : j.Mild y a b) (ready : 2*j.s.high ≤ a) (l : a ≤ t) (e : t ≤ b) : Gap15.viewed j.A y t := by
  intro v k g
  exact q.test j ready (by simp) (l.trans_lt g) (k.trans e)

variable {j}
namespace RecoveryWindow
variable {e : j.RecoveryWindow}

/-- A strike in the test window of pitch k or of a neighbour. -/
def sore (e : j.RecoveryWindow) (k : ℕ) : Prop :=
  ∃ z t, hitAt j.s j.L j.h e.y e.a false z t ∧
    10*Nineteen.place j.s e.y k-41*(j.s.B:ℤ) ≤ 10*z ∧ 10*z < 10*Nineteen.place j.s e.y k+51*(j.s.B:ℤ)

theorem sore_of_scar (h : e.scar k) : e.sore k := by
  obtain ⟨z,t,hit,near⟩ := h
  rw [Ten.in_I] at near
  simp only [ite_true] at near
  have B : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  exact ⟨z,t,hit,by omega,by omega⟩

/-- With all strikes within 10.7 bodies the sore pitches span at most 20. -/
theorem sore_span (close : ∀ {y z t u}, hitAt j.s j.L j.h e.y e.a false y t → hitAt j.s j.L j.h e.y e.a false z u →
      |y-z| < 11*(j.s.B:ℤ)+2*((j.s.B:ℤ)/10)-(j.s.B:ℤ)/2) (hk : e.sore k) (hl : e.sore l) : l ≤ k+19 := by
  obtain ⟨y,t,A,p₀,p₁⟩ := hk
  obtain ⟨z,w,D,q₀,q₁⟩ := hl
  have near := close A D
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  by_contra! far
  have gap : (k:ℤ)*j.s.B+20*j.s.B ≤ (l:ℤ)*j.s.B := by
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right (by omega) pos.le
  rw [abs_lt] at near
  simp only [Nineteen.place] at p₀ p₁ q₀ q₁
  omega

/-- Every pitch of the row is tested from 23 dwells after the strike on. -/
theorem first_tests (hit : e.impact v) (length : v+60000000*j.s.high < e.v) (on : k < j.s.Q)
    (fin : t ≤ v+60000000*j.s.high) : FrontTests j.A (Seventeen.baseAt j.A e.y k) (v+23*j.s.high) t := by
  have clean := e.healing_area hit length
  have warm : 2*j.A.M.P.upper ≤ v+20*j.s.high :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 20) zero_le) le_add_self
  refine ⟨le_trans (mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 23) zero_le) le_add_self,?_⟩
  intro y near w back speed
  have prior : v+20*j.s.high < w := by
    apply lt_of_add_lt_add_right (a:=3*j.s.high)
    calc v+20*j.s.high+3*j.s.high = v+23*j.s.high := by ring
      _ < w+3*j.s.high := back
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

theorem Urgent.mild (q : e.Urgent i v a b) (f : funded j.s) (dates : OrderedSurvey j.s u b v) (on : k < j.s.Q)
    (ok : ¬e.sore k) : j.Mild (Nineteen.place j.s e.y k) u (v+60000000*j.s.high) := by
  intro z lo hi t recent last bad
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  exact ok ⟨z,t,q.supplied f dates on (x:=Nineteen.place j.s e.y k) (by simp) (by rw [abs_le]; omega) recent last bad,lo,hi⟩

/-- A pitch which is not sore holds no foreign cell older than U-6464, from the end of the landing on. -/
theorem Urgent.mild_young (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (on : k < j.s.Q) (ok : ¬e.sore k) (past : b ≤ t) (last : t ≤ v+60000000*j.s.high)
    (other : ¬member j.A (Seventeen.baseAt j.A e.y k) t)
    (live : (j.A.F (j.A.h (Seventeen.baseAt j.A e.y k) t)).kind.live) :
    (j.A.F (j.A.h (Seventeen.baseAt j.A e.y k) t)).age.val + 6463 < j.s.U-1 := by
  by_contra! old
  obtain ⟨u,dates⟩ := q.paid_dates f init big
  have clear := q.mild f dates on ok
  have width : 6463 ≤ 15000000*j.s.Q := by have := q.core.size; omega
  have age : Locus.Mature (atCell j.A ⟨Nineteen.place j.s e.y k,t⟩) (15000000*j.s.Q) :=
    ⟨live,other,old.trans (Nat.add_le_add_left width _)⟩
  have h : u+j.s.high < b := by
    have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
    apply lt_of_lt_of_le _ (le_self_add.trans dates.stop)
    exact add_lt_add_right (lt_mul_of_one_lt_left pos (by norm_num)) _
  have span := last.trans dates.bound
  have read := clear.see j dates.begun (le_self_add.trans h.le) (past.trans last)
  have limit : 15000000*j.s.Q ≤ lossJ j.s := (old_delay (n:=0) (show 25*0 ≤ j.s.Q by simp)).2
  have prior := ((clear.column j dates.begun).short last).old_role
    (j.protocol f).table j.orders span age limit h past read
  exact prior.2 ((q.land.base b ⟨le_self_add.trans q.land.near.le,le_rfl⟩).1.2.2 k on).2
end RecoveryWindow
end Stage
end
end Gacs.Paper.Frontier
