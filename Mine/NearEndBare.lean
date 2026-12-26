module

public import Mine.NearRound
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

/-! A held slot whose opening reaches an end of the row: the struck end pitch has turned by the time the row is observed,
unless an arm of our own colony hangs on it in the last 21 ticks of the period and does not keep up. So `EndTurned` goes from the input and
only that question about the arm is left. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15 NearTurn
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x o : ℤ} {c : Bool} {i m n k : ℕ}
  {a b t u v w : Time} {r : Rims j.s}

/-- Where the opening reaches an end: once the end cell has waited 750 dwells at one of the last 21 ticks, a linked
outer cell is at the same tick, or at the left end and the last tick the outer cell may be the neighbouring
colony's end member at age 0. -/
def EndFollow (j : Stage p d) (o : ℤ) (r : Rims j.s) (a b : Time) : Prop :=
  ∀ c : Bool, (if c then r.L = 0 else r.R = j.s.Q) → ∀ s t, a ≤ s → s+750*j.s.high ≤ t → t ≤ b →
    j.s.U ≤ (lip j o c t 0).age.on+21 →
    (∀ u ∈ Set.Icc s t, (lip j o c u 0).age = (lip j o c t 0).age) →
    siblings (lip j o c t 0) (atCell j.A ⟨Gap15.near j.A (seatAt j o c 0) (!c),t⟩) (!c) →
    (atCell j.A ⟨Gap15.near j.A (seatAt j o c 0) (!c),t⟩).age = (lip j o c t 0).age ∨
      (c = true ∧ (lip j o c t 0).age.on = j.s.U-1 ∧
        (atCell j.A ⟨Gap15.near j.A (seatAt j o c 0) (!c),t⟩).age.on = 0 ∧
        Thirteen.ahead (atCell j.A ⟨Gap15.near j.A (seatAt j o c 0) (!c),t⟩) (lip j o c t 0))

namespace RecoveryWindow
variable {e : j.RecoveryWindow}

theorem NearHeld.shelf (g : e.NearHeld r a (slot j v n)) (q : e.Urgent i v a b) (f : funded j.s)
    (cover : e.nearClear r) (len : 1 ≤ r.length) (short : r.length ≤ 21) (index : n < 1000)
    (tip : if c then r.L = 0 else r.R = j.s.Q)
    (bare : j.EndFollow e.y r (purged j.A (slot j v n)) (j.warmEnd (slot j v n) r)) :
    Shelf j e.y c r.length (purged j.A (slot j v n)+349*j.s.high) (j.warmEnd (slot j v n) r) := by
  have big := q.core.size
  obtain ⟨later,last⟩ := near_dates (j:=j) (r:=r) v index
  have vu : v ≤ slot j v n := le_self_add.trans later
  have ends := r.inside
  have order := r.le
  have open' : purged j.A (slot j v n) ≤ purged j.A (slot j v n)+349*j.s.high := le_self_add
  have clip : j.observeAt (slot j v n) r ≤ j.warmEnd (slot j v n) r := by rw [←observe_end]; exact le_self_add
  have room : purged j.A (slot j v n)+349*j.s.high ≤ j.warmEnd (slot j v n) r :=
    (le_self_add.trans (near_split (j:=j) (u:=slot j v n) len)).trans clip
  have lo : a ≤ purged j.A (slot j v n) := le_self_add.trans (q.land.near.le.trans
    (q.land.drySide.le.trans (vu.trans le_self_add)))
  have safe := watch_attempt q.hit q.room vu last
  have wide : 1000 ≤ j.s.Q := by omega
  unfold Rims.length at len short ⊢
  have bond {t} (ht : t ∈ Set.Icc (purged j.A (slot j v n)+349*j.s.high) (j.warmEnd (slot j v n) r)) {m}
      (hm : m+1 < j.s.Q) (near : m ≤ 20 ∨ j.s.Q ≤ m+22 ∨ m+1 < r.L ∨ r.R ≤ m) : joint j.A e.y t m := by
    by_cases out : m+1 < r.L ∨ r.R ≤ m
    · exact q.near_joint f cover hm out ⟨lo.trans (open'.trans ht.1),ht.2.trans (last.trans q.room.le)⟩
        (fun n o w y => g.outside n o w ⟨y.1,y.2.trans ht.2⟩)
    obtain ⟨w,hw,meet⟩ := g.meets safe room hm (by omega)
    exact g.full.lock f hm hw.1 (hw.2.trans ht.1) ht.2 meet
  refine ⟨wide,short,fun m hm => (g.full _ (seat_lt (by omega))).during open' room le_rfl,
    fun w hw m hm => (g.placed ⟨open'.trans hw.1,hw.2⟩ (seat_lt (by omega))).2,fun w hw m hm => ?_,
    fun w hw => g.quiet_end q f index c ⟨open'.trans hw.1,hw.2⟩,
    fun s t hs st ht => bare c tip s t (open'.trans hs) st ht,fun w hw => ?_⟩
  · cases c
    · simp only [Bool.false_eq_true,ite_false] at tip
      have e' := bond hw (m:=j.s.Q-1-(m+1)) (by omega) (by omega)
      unfold joint at e'
      rw [show j.s.Q-1-(m+1)+1 = j.s.Q-1-m by omega] at e'
      exact Thirteen.swap _ _ true e'
    simp only [ite_true] at tip
    exact bond hw (m:=m) (by omega) (by omega)
  have out : flank (j:=j) r (NearTurn.seat j c (r.R-r.L)) := by
    cases c
    · simp only [Bool.false_eq_true,ite_false] at tip
      simp only [NearTurn.seat,Bool.false_eq_true,ite_false]
      exact ⟨by omega,by omega⟩
    simp only [ite_true] at tip
    simp only [NearTurn.seat,ite_true]
    exact ⟨by omega,by omega⟩
  exact q.near_ages cover out ⟨lo.trans (open'.trans hw.1),hw.2.trans (last.trans q.room.le)⟩ (hw.2.trans last)
    (fun n o w y => g.outside n o w ⟨y.1,y.2.trans hw.2⟩)

/-- The struck end pitch has turned when the row is observed. -/
theorem NearHeld.end_turned (g : e.NearHeld r a (slot j v n)) (q : e.Urgent i v a b) (f : funded j.s)
    (cover : e.nearClear r) (len : 1 ≤ r.length) (short : r.length ≤ 21) (index : n < 1000)
    (bare : j.EndFollow e.y r (purged j.A (slot j v n)) (j.warmEnd (slot j v n) r)) :
    j.EndTurned e.y r (j.observeAt (slot j v n) r) (j.warmEnd (slot j v n) r) := by
  have big := q.core.size
  intro t ht k on out kl kr
  have paid : purged j.A (slot j v n)+349*j.s.high+2814*j.s.high+(r.length:Time)*(2034*j.s.high) ≤ t := by
    refine le_trans ?_ ht.1
    rw [observeAt,serviceTail,ite_eq_left short]
    change _ ≤ purged j.A (slot j v n)+(r.length:Time)*(2174*j.s.high)+2772*j.s.high+(179*j.s.high+168*j.s.high)
    calc
      _ = purged j.A (slot j v n)+(r.length:Time)*(2034*j.s.high)+3163*j.s.high := by ring
      _ ≤ purged j.A (slot j v n)+(r.length:Time)*(2174*j.s.high)+3119*j.s.high := by
        have one : (1:Time) ≤ (r.length:Time) := by exact_mod_cast len
        have h := mul_le_mul_of_nonneg_right one (zero_le : (0:Time) ≤ 140*j.s.high)
        simp only [← NNReal.coe_le_coe,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_one] at h ⊢
        have := j.s.high.coe_nonneg
        linarith
      _ = _ := by ring
  have use (c : Bool) (tip : if c then r.L = 0 else r.R = j.s.Q) (e₀ : NearTurn.seat j c 0 = k) :
      (Seventeen.row j.A e.y t k).age.on+j.s.Q/2+1 < j.s.U := by
    have h := (g.shelf q f cover len short index tip bare).turned paid ht.2.le (Nat.zero_le _)
    unfold NearTurn.lip at h
    rw [e₀] at h
    omega
  have inside := r.inside
  rcases out with zero|top
  · exact use true (by simp only [ite_true]; omega) (by simp [NearTurn.seat]; omega)
  exact use false (by simp only [Bool.false_eq_true,ite_false]; omega) (by simp [NearTurn.seat]; omega)
end RecoveryWindow
end
end Gacs.Paper.Frontier.Stage
