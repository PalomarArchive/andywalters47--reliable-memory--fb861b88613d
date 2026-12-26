module

public import Mine.NearFull
public import Mine.TracesFull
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

/-! Input 1 from two statements: the exterior stands, no band member is forged, and losses come in bursts of
bounded length. After a quiet pair of slots only a worn member can start a new burst; there are at most
two of those, so there are at most two new bursts, and three quiet slots in a row follow. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n : ℕ} {a b c g s t u v w : Time}
  {e : j.RecoveryWindow} {r : Rims j.s}

theorem slot_far (j : Stage p d) (v : Time) (m n : ℕ) :
    slot j v (m+n) = slot j v m+(n:Time)*(54475*j.s.high) := by
  unfold slot; push_cast; ring

/-- A nonmember of the band is young from slot 1 on. -/
theorem Urgent.band_young (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (kr : k < r.R) (lo : v+51190*j.s.high ≤ s)
    (hi : t ≤ v+60000000*j.s.high) :
    Seventeen.young j.A (Seventeen.baseAt j.A e.y k) s t := by
  intro z z₀ z₁ other live
  exact (Nat.le_add_right _ _).trans_lt (
    (q.after_clearance f init big (kr.trans_le r.inside) ⟨lo.trans z₀,z₁.trans hi⟩ other live))

/-- Three quiet pairs, each followed by a loss in the next slot, are impossible within 27 slots. -/
theorem Urgent.no_three_bursts (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (lane : e.Lane r) (m : Fin 3 → ℕ)
    (step₁ : m 0+3 ≤ m 1) (step₂ : m 1+3 ≤ m 2) (span : m 2+3 ≤ m 0+27) (room : m 2+4 ≤ 1100)
    (out : e.planted r a (slot j v (m 2+4)))
    (dry : ∀ t ∈ Set.Icc (slot j v (m 0+1)) (slot j v (m 2+4)), ∀ k, r.L ≤ k → k < r.R →
      ¬e.forged k t)
    (one : ∀ n, ¬e.hit r v (m n+1)) (two : ∀ n, ¬e.hit r v (m n+2))
    (bad : ∀ n, e.hit r v (m n+3)) : False := by
  have low (n) : m 0 ≤ m n := by fin_cases n <;> simp <;> omega
  have high (n) : m n ≤ m 2 := by fin_cases n <;> simp <;> omega
  have worn (n) := q.quiet_loss (m:=m n) f init big lane (by have := high n; omega)
    (fun k o z y => out k o z ⟨y.1,y.2.trans (slot_mono j v (by have := high n; omega))⟩)
    (fun t ht => dry t ⟨(slot_mono j v (by have := low n; omega)).trans ht.1,
      ht.2.trans (slot_mono j v (by have := high n; omega))⟩) (one n) (two n) (bad n)
  choose P G C B W late early worn using worn
  have budget : slot j v (m 2+4) ≤ v+60000000*j.s.high := by
    refine (slot_mono j v room).trans ?_
    unfold slot
    rw [show v+45490*j.s.high+((1100:ℕ):Time)*(54475*j.s.high) = v+59967990*j.s.high by
      push_cast; ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have GB (n) : G n ≤ B n := by rw [←(worn n).mark]; exact le_self_add
  have BW (n) : B n ≤ W n := (worn n).read.le
  have GT (n) : G n ≤ slot j v (m 2+4) := (GB n).trans ((BW n).trans ((early n).trans
    (slot_mono j v (by have := high n; omega))))
  have CG (n) : C n+1134*j.s.high = G n := by
    have h : C n+1134*j.s.high+266*j.s.high = G n+266*j.s.high := by
      rw [(worn n).mark,←(worn n).long]; ring
    exact add_right_cancel h
  have start : v+51190*j.s.high ≤ C 0 := by
    refine le_trans ?_ (worn 0).after
    refine le_trans ?_ (slot_mono j v (by omega : 1 ≤ m 0+1))
    unfold slot
    rw [add_assoc,Nat.cast_one,one_mul,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have rows := span_rows (u:=v+45490*j.s.high) q.hit q.room le_self_add budget
  have ps : purged j.A (v+45490*j.s.high) = v+51190*j.s.high := by
    change v+45490*j.s.high+5700*j.s.high = _; ring
  rw [ps] at rows
  -- The first date of a later quiet stretch comes after an earlier loss.
  have order (n n' : Fin 3) (h : m n+3 ≤ m n') : W n ≤ C n' :=
    (early n).trans ((slot_mono j v (by omega)).trans (worn n').after)
  have after (n) : C 0 ≤ C n := by
    rcases eq_or_ne n 0 with rfl|ne
    · exact le_rfl
    refine le_trans ?_ (order 0 n (by fin_cases n <;> simp_all ; omega))
    exact (le_self_add.trans (CG 0).le).trans ((GB 0).trans (BW 0))
  have tops (n) : G 0 ≤ G n := by rw [←CG 0,←CG n]; exact add_le_add_left (after n) _
  have near (n) : G n ≤ C 0+((1549000:ℕ):Time)*j.s.high := by
    refine (GT n).trans ?_
    refine le_trans (slot_mono j v (by omega : m 2+4 ≤ m 0+1+27)) ?_
    rw [slot_far]
    refine add_le_add (worn 0).after ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have run (n) : MemberRun j.A (Seventeen.baseAt j.A e.y (P n)) (C 0) (G n) := by
    have on : P n < j.s.Q := by have := (worn n).hi; have := lane.h; omega
    refine spent_resident f ((rows _ on).narrow start ((GT n).trans le_rfl))
      (q.band_young f init big (worn n).hi start ((GT n).trans budget))
      ((after n).trans (le_self_add.trans (CG n).le)) (near n) ?_ (worn n).spent
    have on' := (worn n).fixed
    refine (on'.run on ⟨on'.order,le_rfl⟩ (worn n).live).live _ ⟨le_self_add.trans (CG n).le,GB n⟩
  have differ (n n' : Fin 3) (h : m n+3 ≤ m n') : P n ≠ P n' := by
    intro eq
    refine (worn n).gone ?_
    rw [eq]
    exact (run n').live _ ⟨(after n).trans ((le_self_add.trans (CG n).le).trans ((GB n).trans (BW n))),
      (order n n' h).trans (le_self_add.trans (CG n').le)⟩
  have inj : Function.Injective P := by
    intro n n' eq
    by_contra ne
    have cases' : m n+3 ≤ m n' ∨ m n'+3 ≤ m n := by
      fin_cases n <;> fin_cases n' <;> simp_all <;> omega
    rcases cases' with h|h
    · exact differ n n' h eq
    exact differ n' n h eq.symm
  have big {s t : Time} (st : s ≤ t) : C 0+s*j.s.high ≤ C 0+t*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right st zero_le) _
  have first := (worn 0).fixed.cut le_rfl (le_self_add.trans (CG 0).le) (GB 0)
  have mid : C 0+440*j.s.high ≤ G 0 := (big (by norm_num)).trans (CG 0).le
  have ac : a ≤ C 0 := le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
    (le_self_add.trans start)))
  have dry₀ : ∀ n < j.s.Q, ∀ z ∈ Set.Icc (C 0) (G 0), member j.A (Seventeen.baseAt j.A e.y n) z →
      Support.frayed j e.y n z →
      ¬((j.fields.repair (j.h (Seventeen.baseAt j.A e.y n) z)).doomed = true ∧
        j.s.U-2*j.s.Q < (j.fields.repair (j.h (Seventeen.baseAt j.A e.y n) z)).age.val) := by
    intro n on z hz live fray old
    have top := hz.2.trans (GT 0)
    by_cases band : r.L ≤ n ∧ n < r.R
    · exact dry z ⟨(worn 0).after.trans hz.1,top⟩ n band.1 band.2 ⟨live,old,fray⟩
    exact q.near_dry lane.cover.near_clear ⟨on,by omega⟩
      ⟨ac.trans hz.1,(top.trans budget).trans q.room.le⟩ (top.trans budget)
      (fun n o z' y => out n o z' ⟨y.1,y.2.trans top⟩) old
  refine q.no_three f lane (first.cut le_rfl le_self_add mid)
    (big (by norm_num)) start ((mid.trans (GT 0)).trans budget)
    (fun k o z y => out k o z ⟨y.1,y.2.trans (mid.trans (GT 0))⟩) P inj
    (fun n => (worn n).lo) (fun n => (worn n).hi)
    (fun n => (run n).until le_self_add (mid.trans (tops n))) (fun n => ?_)
  refine first.exposed_late f lane.l lane.h (worn n).lo (worn n).hi
    ((run n).until (le_self_add.trans (CG 0).le) (tops n)) dry₀ (fun z hz => ?_)
    (q.tied f lane.cover ac ((GT 0).trans budget) (fun k o z y => out k o z ⟨y.1,y.2.trans (GT 0)⟩))
    (big (by norm_num)) ?_
  · obtain ⟨i,_,lt,gt,open'⟩ := spent_open (run n) (near n) (worn n).spent
      ((big (by norm_num)).trans hz.1) (hz.2.trans (tops n))
    exact ⟨i,lt,gt,open'⟩
  rw [add_assoc,←add_mul]
  exact (big (by norm_num)).trans (CG 0).le
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section

/-- One incident. For some N ≤ 9: up to slot 11+3N the exterior of a lane stands, from slot 2 on
the band has no forged member, and any N+2 slots in a row contain two in a row without a loss. -/
def Settles {D : Design} {δ : ℝ} {j : Stage D δ} (e : j.RecoveryWindow) (a v : Time) : Prop :=
  ∃ r', e.Lane r' ∧ 130 ≤ r'.L ∧ r'.R+130 ≤ j.s.Q ∧
    ∃ N ≤ 9, e.planted r' a (slot j v (11+3*N)) ∧
      (∀ t ∈ Set.Icc (slot j v 2) (slot j v (11+3*N)), ∀ k, r'.L ≤ k → k < r'.R → ¬e.forged k t) ∧
      ∀ s, 2 ≤ s → s ≤ 8+2*N → ∃ i, s ≤ i ∧ i ≤ s+N ∧ ¬e.hit r' v i ∧ ¬e.hit r' v (i+1)

/-- What is left of input 1, for strikes of at most 19 pitches. A 21 wide strike can lose a lip in
simulation, so the planted clause is not asked there. -/
def SettleL : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r →
      ¬nearTipL e → ¬wide e → ¬e.lit v → Settles e a v

/-- Three slots in a row without a loss, for one incident of any width. -/
theorem three_of_settles {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} (init : j.startBirth)
    {e : j.RecoveryWindow} {i v a b r} (rem : e.Remaining i v a b r) (h : Settles e a v) :
    ∃ r', e.Lane r' ∧ 130 ≤ r'.L ∧ r'.R+130 ≤ j.s.Q ∧
      ∃ m, m+3 < 1100 ∧ e.planted r' a (slot j v (m+3)+3700*j.s.high) ∧
        ∀ i ≤ 2, ¬e.hit r' v (m+1+i) := by
  obtain ⟨r',shape,l,hr,N,small,out,dry,quiet⟩ := h
  refine ⟨r',shape,l,hr,?_⟩
  by_contra! none
  have next (i : ℕ) (two : 2 ≤ i) (last : i ≤ 8+3*N) (x : ¬e.hit r' v i) (y : ¬e.hit r' v (i+1)) :
      e.hit r' v (i+2) := by
    by_contra z
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i by omega)
    have top : slot j v (m+3)+3700*j.s.high ≤ slot j v (11+3*N) := by
      refine le_trans ?_ (slot_mono j v (by omega : m+3+1 ≤ 11+3*N))
      rw [slot_step j v (m+3)]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num : (3700:Time) ≤ 54475) zero_le) _
    obtain ⟨c,hc,bad⟩ := none m (by omega) (fun k o t ht => out k o t ⟨ht.1,ht.2.trans top⟩)
    interval_cases c
    · exact x bad
    · exact y bad
    exact z bad
  obtain ⟨p,p₀,p₁,p₂,p₃⟩ := quiet 2 le_rfl (by omega)
  have ph := next p p₀ (by omega) p₂ p₃
  obtain ⟨q,q₀,q₁,q₂,q₃⟩ := quiet (p+3) (by omega) (by omega)
  have qh := next q (by omega) (by omega) q₂ q₃
  obtain ⟨o,o₀,o₁,o₂,o₃⟩ := quiet (q+3) (by omega) (by omega)
  have oh := next o (by omega) (by omega) o₂ o₃
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ p by omega)
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ q by omega)
  obtain ⟨o,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ o by omega)
  refine rem.toUrgent.no_three_bursts (Stage.paid (Assembly.receiver.room g) j) init
    (le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)) shape ![p,q,o]
    (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
    (fun k u t ht => out k u t ⟨ht.1,ht.2.trans (slot_mono j v (by simp; omega))⟩)
    (fun t ht => dry t ⟨(slot_mono j v (by simp; omega)).trans ht.1,
      ht.2.trans (slot_mono j v (by simp; omega))⟩) ?_ ?_ ?_
  · intro n; fin_cases n <;> assumption
  · intro n; fin_cases n <;> assumption
  intro n; fin_cases n <;> assumption

theorem actual_of_settle (one : SettleL) (two : LongClocks) (three : NearTipL) (four : WideStrike) :
    actualOn ‹_› :=
  actual_of_three (fun g j init e req _ _ _ _ _ rem tip w dark =>
    three_of_settles init rem (one g j init e req rem tip w dark)) two three four
end
end Gacs.Paper.Frontier.GTargets
#print axioms Gacs.Paper.Frontier.GTargets.three_of_settles
#print axioms Gacs.Paper.Frontier.GTargets.actual_of_settle
