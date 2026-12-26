module

public import Cut22.Seeds
public import Release22.Result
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

/-! The restricted physical premise for the two-window argument.
The hit can occur on either side. Its support must be off the true brink. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Seventeen.Locus Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {a b t v w : Time} {n m i : ℕ} {O : ℤ} {e : j.RecoveryWindow}

def NoRetire (j : Stage p d) (x : ℤ) (a b : Time) : Prop :=
  ∀ u v, a ≤ v → v ≤ b → u < v → v ≤ u+j.s.high → producedAt j.A x u v → ¬retiresHere j x u

/-- Temporary input. Over a single 375 billion H interval in the physical chart,
it suffices to see three empty H at its end. -/
def ClipClear : Prop :=
  ∀ {p : Design} {d : ℝ} (j : Stage p d), funded j.s → 900000000000 ≤ j.s.Q →
  ∀ {O n w b}, BandSupply j O n w b → n < j.s.Q → ∀ c : Bool,
    (if c then center j.s ≤ (n:ℤ)+21 ∧ (n:ℤ) ≤ center j.s+86
      else (n:ℤ) ≤ center j.s+21 ∧ center j.s ≤ (n:ℤ)+86) →
    ∀ (A : ℕ), w+1000000*j.s.high ≤ (A:Time) → (A:Time)+375000000000*j.s.high+3*j.s.high ≤ b →
      NoRetire j (O+center j.s*j.s.B) (A:Time) ((A:Time)+375000000000*j.s.high) →
      ∀ m : ℕ, 1 ≤ m → m ≤ 108 → ∀ z, (A:Time)+374999999997*j.s.high ≤ z → z ≤ (A:Time)+375000000000*j.s.high →
        ¬belonging j.A O (O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B) z

private theorem windows (wall : BandSupply j O n w b) (size : 900000000000 ≤ j.s.Q) (f : funded j.s)
    (edge : (n:ℤ) ≤ center j.s+86 ∧ center j.s ≤ (n:ℤ)+86) :
    ∃ A : ℕ, w+1000000*j.s.high ≤ (A:Time) ∧
      (A:Time)+375000000000*j.s.high+10*j.s.high ≤ b ∧
      NoRetire j (O+center j.s*j.s.B) (A:Time) ((A:Time)+375000000000*j.s.high) := by
  let H := Eleven.upper j.s.plan.R j.s.n
  have cast : (H:Time) = j.s.high := rfl
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have h1 : 1 ≤ j.s.high := by
    rw [←cast] at pos ⊢
    have h : 0 < H := by exact_mod_cast pos
    exact_mod_cast h
  let I := ⌊w⌋₊+1000000000*H
  let J := ⌊w⌋₊+400000000000*H
  have cI : (I:Time) = (⌊w⌋₊:Time)+1000000000*j.s.high := by unfold I; push_cast; rw [cast]
  have cJ : (J:Time) = (⌊w⌋₊:Time)+400000000000*j.s.high := by unfold J; push_cast; rw [cast]
  have price : w+1000000*j.s.high ≤ (I:Time) ∧ (I:Time)+375000000000*j.s.high+j.s.high < (J:Time) ∧
      (J:Time)+375000000000*j.s.high ≤ (I:Time)+800000000000*j.s.high ∧
      (J:Time)+375000000000*j.s.high+10*j.s.high ≤ b := by
    rw [cI,cJ,wall.when']
    have floor := Nat.floor_le (show 0 ≤ w from zero_le)
    have ceil := Nat.lt_floor_add_one w
    simp only [← NNReal.coe_le_coe, ← NNReal.coe_lt_coe, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat,
      NNReal.coe_one] at floor ceil h1 pos ⊢
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  obtain ⟨warm,sep,span,stop⟩ := price
  have sub : (I:Time) ≤ (J:Time) := le_self_add.trans (le_self_add.trans sep.le)
  have toward : (I:Time)+375000000000*j.s.high ≤ (J:Time)+375000000000*j.s.high := add_le_add_left sub _
  have site : |O+center j.s*j.s.B-Nineteen.place j.s O n| ≤ 312*(j.s.B:ℤ) := by
    unfold Nineteen.place
    have eq : O+center j.s*j.s.B-(O+(n:ℤ)*j.s.B) = (center j.s-n)*(j.s.B:ℤ) := by ring
    rw [eq,abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ j.s.B)]
    exact mul_le_mul_of_nonneg_right (by rw [abs_le]; omega) (by positivity)
  have cover (x : Time) (l : (I:Time) < x) (h : x ≤ (J:Time)+375000000000*j.s.high) :=
    wall.tests _ site _ (le_self_add.trans (warm.trans l.le)) ((add_le_add h (mul_le_mul_of_nonneg_right
      (by norm_num : (3:Time) ≤ 10) pos.le)).trans stop)
  rcases one_clear_slot f size cover span sep with h|h
  · exact ⟨I,warm,(add_le_add_left toward _).trans stop,h⟩
  exact ⟨J,warm.trans sub,stop,h⟩

theorem Urgent.center_past (q : e.Urgent i v a b) (f : funded j.s) (big : 400000000 ≤ p.plan.R)
    (clip : ClipClear) : e.CenterBandPast b := by
  intro c O n m z diff on near edge one small early late
  have size := j.settled_width big
  obtain ⟨w,wall⟩ := q.band_supply f big diff on near
  have bound : (n:ℤ) ≤ center j.s+86 ∧ center j.s ≤ (n:ℤ)+86 := by split at edge <;> omega
  obtain ⟨A,lo,hi,g⟩ := windows wall size f bound
  have clean := clip j f size wall on c edge A lo
    ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans hi) g
  have endTime : (A:Time)+375000000000*j.s.high ≤ z := le_of_add_le_add_right (hi.trans early)
  change ¬belonging j.A O (O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B) z
  refine wall.no_later size f (c:=c) on (by split <;> omega) (A:=(A:Time)+374999999997*j.s.high)
    (le_trans ?_ (lo.trans le_self_add)) ?_ (le_trans ?_ endTime) late one small
  · exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  · intro k lk hk r lr hr
    rw [show (A:Time)+374999999997*j.s.high+3*j.s.high = (A:Time)+375000000000*j.s.high by ring] at hr
    exact clean k lk hk r lr hr
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _


/-- The EndCore cases are strictly inside the covering range. -/
theorem Urgent.core_inside (q : e.Urgent i v a b) {r : Rims j.s} {l h : Time}
    (mid : e.EndOver r l h) : e.EndCore r l h := by
  have size := q.core.size
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have half : center j.s = (j.s.Q:ℤ)/2 := rfl
  have up : (center j.s+157)*(j.s.B:ℤ) ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have down : 0 ≤ (center j.s-156)*(j.s.B:ℤ) := mul_nonneg (by omega) pos.le
  have down' : (center j.s-156)*(j.s.B:ℤ) ≤ (center j.s-22)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have up' : (center j.s+22)*(j.s.B:ℤ) ≤ ((j.s.Q:ℤ)-1)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have w₀ : (center j.s+157)*(j.s.B:ℤ) ≤ (center j.s+301)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have w₂ : (center j.s-300)*(j.s.B:ℤ) ≤ (center j.s-156)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  intro t ht x mem
  obtain ⟨left,right⟩ := mid t ht x mem
  constructor
  · intro tip far deep
    exact left tip (by omega) (by omega) (fun h => by have := h.1; omega)
  intro tip far deep
  exact right tip (by omega) (by omega) (fun h => by have := h.1; omega)

/-- The same worn-loss interface, without any assumption about overlappers. -/
structure EndWork (e : j.RecoveryWindow) (r : Rims j.s) (v a : Time) (X : Finset ℕ) : Prop where
  ten : X.card ≤ 10
  stand : ∀ m, 1 ≤ m → m ≤ 990 → e.quietFirst r v X m → e.planted r a (slot j v (m+4)+3700*j.s.high)
  root : (∀ m, 1 ≤ m → m ≤ 990 → ¬e.quietAt r v X m) → e.EndRooted r v {o | e.wornDate r v o} X
  rim : ∀ m, 1 ≤ m → m ≤ 990 → e.quietAt r v X m → e.quietFirst r v X m →
    ¬j.RimLate e.y (slot j v m) (slot j v (m+4)+3700*j.s.high)
  turned : ∀ m, 1 ≤ m → m ≤ 990 → e.quietAt r v X m → e.quietFirst r v X m →
    (∀ t ∈ Set.Icc (j.observeAt (slot j v (m+2)) r) (j.warmEnd (slot j v (m+2)) r), ∀ k, k+1 < j.s.Q →
      joint j.A e.y t k) → j.EndTurned e.y r (j.observeAt (slot j v (m+2)) r) (j.warmEnd (slot j v (m+2)) r)

end
end Gacs.Paper.Frontier.Stage.RecoveryWindow

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Gap15
open Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section

def ReachWithoutCore : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → nearTipL e → ¬e.lit v →
      ¬offEnds e → ¬brink e → ∃ r' : Seventeen.Rims j.s, e.nearClear r' ∧ (r'.L = 0 ∨ r'.R = j.s.Q) ∧ e.Snug r' ∧
        ∃ X, e.EndWork r' v a X


theorem restore_core (clip : ClipClear) (worn : ReachWithoutCore) : NearReachWorn := by
  intro g j init e req i v a b r rem tip dark off near
  obtain ⟨r',clear,edge,snug,X,run⟩ := worn g j init e req rem tip dark off near
  refine ⟨r',clear,edge,snug,X,run.ten,run.stand,run.root,?_,run.rim,run.turned⟩
  intro m one room _ first
  have q := rem.toUrgent
  have f := Stage.paid (Assembly.receiver.room g) j
  have large := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  have deep : 22 ≤ r'.length ∧ e.Apart true ∧ e.Apart false := by
    unfold brink at near
    push Not at near
    obtain ⟨⟨k,on,hit,far⟩,l,on',hit',far'⟩ := near
    have low : ¬(k < r'.L ∨ r'.R ≤ k) := fun h => clear k on h hit
    have low' : ¬(l < r'.L ∨ r'.R ≤ l) := fun h => clear l on' h hit'
    refine ⟨?_,apart_left far hit,apart_right (by omega) hit'⟩
    unfold Rims.length
    rcases edge with g|g <;> omega
  have base : v+22*j.s.high+6596*j.s.high ≤ slot j v m := by
    unfold Stage.RecoveryWindow.slot
    rw [add_assoc,add_assoc,←add_mul]
    exact add_le_add_right ((mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans le_self_add) _
  have last : slot j v (m+4)+3700*j.s.high ≤ v+60000000*j.s.high := by
    refine (add_le_add_left (slot_mono j v (show m+4 ≤ 1000 by omega)) _).trans ?_
    unfold Stage.RecoveryWindow.slot
    rw [show v+45490*j.s.high+((1000:ℕ):Time)*(54475*j.s.high)+3700*j.s.high = v+54524190*j.s.high by push_cast; ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

  exact q.core_inside (q.over_from_past f init large clear deep.1 snug deep.2.1 deep.2.2 base last
    (run.stand m one room first) (q.center_past f large clip))

theorem clip_to_tip (clip : ClipClear) (work : LateSnap) (tight : BareBrink)
    (reach : ReachWithoutCore) (fresh : FreshEnds) : TipOrLate :=
  tip_late_of_bare work tight (restore_core clip reach) fresh

end
end Gacs.Paper.Frontier.GTargets
