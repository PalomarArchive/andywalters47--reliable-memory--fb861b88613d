module

public import Bind22.WallSlot
public import Middle22.Result
public import Bind22.Span
public import Middle22.Pin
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
open Gacs.Paper.Frontier.GTargets (HitTwelve)
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {i k : ℕ} {a b v : Time}

/-- An opening of 23 to 42 pitches at an end of the row, around the whole strike, whose last 21 pitches at the end and
those beyond them are not sore. -/
structure WideEnd (e : j.RecoveryWindow) (r : Rims j.s) : Prop where
  clear : e.nearClear r
  snug : e.Snug r
  long : r.L+23 ≤ r.R
  size : r.R ≤ r.L+42
  ends : (r.L = 0 ∧ r.R+22 ≤ j.s.Q ∧ ∀ k, k+22 ≤ r.R → ¬e.sore k) ∨
    (r.R = j.s.Q ∧ 22 ≤ r.L ∧ ∀ k, r.L+21 ≤ k → k < j.s.Q → ¬e.sore k)

theorem WideEnd.edge {r : Rims j.s} (h : e.WideEnd r) : r.L = 0 ∨ r.R = j.s.Q := h.ends.imp (·.1) (·.1)

/-- The last struck pitch. -/
theorem last_scar (some : ∃ k < j.s.Q, e.scar k) : ∃ m < j.s.Q, e.scar m ∧ ∀ k < j.s.Q, e.scar k → k ≤ m := by
  obtain ⟨k,on,hit⟩ := some
  obtain ⟨m,hm,top⟩ := ((Finset.range j.s.Q).filter e.scar).exists_max_image id ⟨k,by simp [on,hit]⟩
  simp only [Finset.mem_filter,Finset.mem_range] at hm top
  exact ⟨m,hm.1,hm.2,fun k on hit => top k ⟨on,hit⟩⟩

/-- The first struck pitch. -/
theorem first_scar (some : ∃ k < j.s.Q, e.scar k) : ∃ m < j.s.Q, e.scar m ∧ ∀ k < j.s.Q, e.scar k → m ≤ k := by
  obtain ⟨k,on,hit⟩ := some
  obtain ⟨m,hm,low⟩ := ((Finset.range j.s.Q).filter e.scar).exists_min_image id ⟨k,by simp [on,hit]⟩
  simp only [Finset.mem_filter,Finset.mem_range] at hm low
  exact ⟨m,hm.1,hm.2,fun k on hit => low k ⟨on,hit⟩⟩

/-- A strike with a pitch among the last 23 at an end, but not wholly among the last 21, has such an opening, and the
members outside it stand to dusk55. -/
theorem Urgent.wide_end (span : HitTwelve) (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (near : ∃ k < j.s.Q, e.scar k ∧ (k < 23 ∨ j.s.Q ≤ k+23))
    (low : ∃ k < j.s.Q, e.scar k ∧ 21 ≤ k) (high : ∃ k < j.s.Q, e.scar k ∧ k+22 ≤ j.s.Q) :
    ∃ r : Rims j.s, e.WideEnd r ∧ e.heldFlanks r a (dusk55 j v) := by
  have size := q.core.size
  obtain ⟨n,on,hit,side⟩ := near
  obtain ⟨M,MQ,hM,top⟩ := last_scar ⟨n,on,hit⟩
  obtain ⟨m,mQ,hm,bot⟩ := first_scar ⟨n,on,hit⟩
  have wide {k : ℕ} (h : e.scar k) : M ≤ k+17 ∧ k ≤ m+17 :=
    ⟨GTargets.scar_span span e h hM,GTargets.scar_span span e hm h⟩
  obtain ⟨o,win⟩ := sore_window span e
  have sM := win M (sore_of_scar hM)
  have sm := win m (sore_of_scar hm)
  have date : dusk55 j v ≤ v+(1528000+((1:ℕ):Time)*1540000)*j.s.high := by
    unfold dusk55
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have := wide hM
  have := wide hit
  have nM := top n on hit
  have mn := bot n on hit
  rcases side with left|right
  · obtain ⟨l,lQ,hl,l21⟩ := low
    have lM := top l lQ hl
    let r₀ : Rims j.s := ⟨0,M+1,by omega,by omega,by unfold delta; omega,fun h => absurd h (by omega)⟩
    let r : Rims j.s := ⟨0,M+2,by omega,by omega,by unfold delta; omega,fun h => absurd h (by omega)⟩
    have held := q.held_layers f init big (ρ:=fun n => if n = 0 then r₀ else r)
      (fun k on out hk => by
        have := top k on hk
        simp only [ite_true] at out
        rcases out with out|out
        · exact absurd out (by change ¬k < 0; omega)
        · change M+1 ≤ k at out; omega)
      (fun n => by
        by_cases h : n = 0
        · rw [ite_eq_left h]; exact ⟨.inl rfl,.inr (by change M+1+22 ≤ _; omega)⟩
        · rw [ite_eq_right h]; exact ⟨.inl rfl,.inr (by change M+2+22 ≤ _; omega)⟩) 1 (by omega)
      (fun n h => by
        obtain rfl : n = 0 := by omega
        simpa using around_right (r:=r₀) (r':=r) rfl rfl)
    simp only [one_ne_zero,ite_false] at held
    refine ⟨r,⟨held.1,⟨fun _ k kQ hk => ?_,fun h => ?_⟩,?_,?_,.inl ⟨rfl,?_,fun k hk bad => ?_⟩⟩,
      fun k fl u hu => held.2 k fl u ⟨hu.1,hu.2.trans date⟩⟩
    · have := wide hk
      change M+2 ≤ k+21; omega
    · change M+2 = j.s.Q at h; omega
    · change 0+23 ≤ M+2; omega
    · change M+2 ≤ 0+42; omega
    · change M+2+22 ≤ j.s.Q; omega
    have := win k bad
    change k+22 ≤ M+2 at hk; omega
  obtain ⟨l,lQ,hl,l22⟩ := high
  have ml := bot l lQ hl
  let r₀ : Rims j.s := ⟨m,j.s.Q,by omega,le_rfl,by unfold delta; omega,fun _ h => absurd h (lt_irrefl _)⟩
  let r : Rims j.s := ⟨m-1,j.s.Q,by omega,le_rfl,by unfold delta; omega,fun _ h => absurd h (lt_irrefl _)⟩
  have held := q.held_layers f init big (ρ:=fun n => if n = 0 then r₀ else r)
    (fun k on out hk => by
      have := bot k on hk
      simp only [ite_true] at out
      rcases out with out|out
      · change k < m at out; omega
      · change j.s.Q ≤ k at out; omega)
    (fun n => by
      by_cases h : n = 0
      · rw [ite_eq_left h]; exact ⟨.inr (by change 22 ≤ m; omega),.inl rfl⟩
      · rw [ite_eq_right h]; exact ⟨.inr (by change 22 ≤ m-1; omega),.inl rfl⟩) 1 (by omega)
    (fun n h => by
      obtain rfl : n = 0 := by omega
      simpa using around_left (r:=r₀) (r':=r) rfl (by change m-1+1 = m; omega))
  simp only [one_ne_zero,ite_false] at held
  refine ⟨r,⟨held.1,⟨fun h => ?_,fun _ k kQ hk => ?_⟩,?_,?_,.inr ⟨rfl,?_,fun k hk kQ bad => ?_⟩⟩,
    fun k fl u hu => held.2 k fl u ⟨hu.1,hu.2.trans date⟩⟩
  · change m-1 = 0 at h; omega
  · have := wide hk
    change k < m-1+21; omega
  · change m-1+23 ≤ j.s.Q; omega
  · change j.s.Q ≤ m-1+42; omega
  · change 22 ≤ m-1; omega
  have := win k bad
  change m-1+21 ≤ k at hk; omega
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
set_option autoImplicit false

def EndSeeds : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → ∀ r' : Rims j.s, e.WideEnd r' →
      e.heldFlanks r' a (dusk55 j v) →
      (r'.R = j.s.Q → e.SeedRight r' v (dusk55 j v)) ∧ (r'.L = 0 → e.SeedLeft r' v (dusk55 j v))
end
end Gacs.Paper.Frontier.GTargets
