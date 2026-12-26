module

public import Mine.EarlyCall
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

/-! §17.2. Counting the calls of one column that stays a member. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Chain Gap15
open scoped Classical ENNReal Control
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {a s t u b X T : Time}

theorem few {n c : ℕ} (cost : s+(n:Time)*j.M.P.lower ≤ t+j.M.P.lower)
    (short : t ≤ s+(c:Time)*j.s.high) : 2*n ≤ 3*c+2 := by
  by_contra! big
  have h : 2*j.M.P.upper ≤ 3*j.M.P.lower := (limits j.s).2.2.2.2
  have pos := j.M.P.pos
  change t ≤ s+(c:Time)*j.M.P.upper at short
  have r := mul_le_mul_of_nonneg_left h (zero_le : 0 ≤ (c:Time))
  have q := mul_le_mul_of_nonneg_right (show ((3*c+3:ℕ):Time) ≤ ((2*n:ℕ):Time) by exact_mod_cast big)
    (zero_le : 0 ≤ j.M.P.lower)
  rw [←NNReal.coe_lt_coe] at pos
  rw [←NNReal.coe_le_coe] at r q short cost
  push_cast at pos r q short cost
  linarith

/-- The state read by a call is the state at some date of the run. -/
theorem Call.held (c : Call j x u b) (ab : a < b) : ∃ w, a ≤ w ∧ u ≤ w ∧ w < b ∧ j.h x w = j.h x u :=
  ⟨max a u,le_max_left _ _,le_max_right _ _,max_lt ab c.lt,c.still _ (le_max_right _ _) (max_lt ab c.lt)⟩

theorem Call.member (c : Call j x u b) (run : MemberRun j.A x a T) (ab : a < b) (bT : b ≤ T) :
    (j.data x u).kind = .member ∧ (j.data x b).kind = .member := by
  obtain ⟨w,aw,_,wb,e⟩ := c.held ab
  have l := run.live w ⟨aw,wb.le.trans bT⟩
  change (j.data x w).kind = _ at l
  unfold data at *
  rw [e] at l
  exact ⟨l,run.live b ⟨ab.le,bT⟩⟩

/-- Every switch of a member column is one call between two members. -/
theorem switch_call (run : MemberRun j.A x a T) (ab : a < b) (bT : b ≤ T) (sw : switch j.h x b) :
    ∃ u, Call j x u b ∧ (j.data x u).kind = .member ∧ (j.data x b).kind = .member ∧
      LipCount.Turned (j.inputAt x u) (j.data x b) := by
  have reg : Regular j.M.L.vacancy j.M.B j.h := j.ground.regular
  obtain ⟨r,stamp,rb,_⟩ := prior reg.finite (zero_le.trans_lt ab) sw
  have base : j.h x (max a r) = j.h x r :=
    throughout reg.right rb (le_max_right a r) (max_lt ab rb.1)
  have memr := run.live (max a r) ⟨le_max_left _ _,(max_lt ab rb.1).le.trans bT⟩
  change (j.data x (max a r)).kind = .member at memr
  have memr' : (j.data x r).kind = .member := by unfold data at *; rwa [base] at memr
  obtain ⟨u,_,_,c⟩ := call_of rb stamp (memr'.trans_ne (by decide)) (run.tests b ⟨ab.le,bT⟩)
  obtain ⟨m,n⟩ := c.member run ab bT
  exact ⟨u,c,m,n,LipCount.turned c.act m n⟩

/-- An unmarked member had no running timer. -/
theorem cold_sync (run : MemberRun j.A x a t) (warm : a+2*j.s.high ≤ t)
    (bare : (j.data x t).repair.frozen.val = 0) : (j.data x t).syncWait.val = 0 := by
  obtain ⟨u,au,ut,_,call⟩ := run.latest warm
  have step := j.physical (atTime j.h u) x _ call
  by_contra no
  obtain ⟨ok,_,same,_⟩ := LipCount.meter_call step (run.live u ⟨au,ut.le⟩)
    (run.live t ⟨run.first,le_rfl⟩) (Nat.pos_of_ne_zero no)
  obtain ⟨_,_,_,v,aim,_⟩ := ok
  change (j.data x t).repair.frozen = _ at same
  rw [←same] at aim
  unfold points at aim
  split_ifs at aim <;> omega

/-- From an unmarked state on, the timer pays one lower dwell for each unit. -/
theorem meter_paid (run : MemberRun j.A x s t) (zero : (j.data x s).syncWait.val = 0) :
    ∃ n : ℕ, s+(n:Time)*j.M.P.lower ≤ t+j.M.P.lower ∧ (j.data x t).syncWait.val ≤ n := by
  have main : j.fundedAt x s t (fun n z => z.kind = .member ∧ z.syncWait.val ≤ n) := by
    refine pay_calls _ run.first (fun u l h => run.tests u ⟨l.le,h⟩)
      ⟨run.live s ⟨le_rfl,run.first⟩,zero.le⟩ (fun _ _ q => q.1.trans_ne (by decide)) ?_
    rintro b ab bt _ u _ _ _ follow n _ ⟨m,c⟩
    have now := run.live b ⟨ab.le,bt⟩
    have := LipCount.sync_step follow m now
    exact ⟨now,this.trans (Nat.succ_le_succ c)⟩
  obtain ⟨n,cost,⟨_,c⟩,_⟩ := main
  exact ⟨n,cost,c⟩

/-- An unmarked member column only climbs, one unit a call at most. -/
theorem climb (run : MemberRun j.A x s t)
    (bare : ∀ w ∈ Set.Icc s t, (j.data x w).repair.frozen.val = 0) :
    ∃ n : ℕ, s+(n:Time)*j.M.P.lower ≤ t+j.M.P.lower ∧ ∃ m : ℕ, m ≤ n ∧
      LipCount.shifts (j.data x s).repair.toCell (j.data x t).repair.toCell m := by
  have main : j.fundedAt x s t (fun n z => z.kind = .member ∧ z.repair.frozen.val = 0 ∧ ∃ m : ℕ, m ≤ n ∧
      LipCount.shifts (j.data x s).repair.toCell z.repair.toCell m) := by
    refine pay_calls _ run.first (fun u l h => run.tests u ⟨l.le,h⟩)
      ⟨run.live s ⟨le_rfl,run.first⟩,bare s ⟨le_rfl,run.first⟩,0,le_rfl,LipCount.shifts_zero rfl⟩
      (fun _ _ q => q.1.trans_ne (by decide)) ?_
    rintro b ab bt _ u _ _ _ follow n _ ⟨m,fr,k,kn,sh⟩
    have now := run.live b ⟨ab.le,bt⟩
    refine ⟨now,bare b ⟨ab.le,bt⟩,?_⟩
    cases LipCount.turned follow m now with
    | stay h => exact ⟨k,by omega,fun a ha => by simpa using h _ (sh a ha)⟩
    | rise h _ _ _ =>
      refine ⟨k+1,by omega,fun a ha => ?_⟩
      have := h _ (sh a ha)
      push_cast
      rwa [←add_assoc]
    | pull _ mark => exact (mark fr).elim
  obtain ⟨n,cost,⟨_,_,c⟩,_⟩ := main
  exact ⟨n,cost,c⟩

/-- With M counts left the age stands still for M-1 calls, as long as no pull can be paid. -/
theorem hold {K M : ℕ} (run : MemberRun j.A x s t)
    (top : ∀ w ∈ Set.Icc s t, (j.data x w).repair.age.on+4*j.s.Q < j.s.U)
    (meter : (j.data x s).syncWait.val ≤ K) (wait : M ≤ (j.data x s).marchWait.val) :
    ∃ n : ℕ, s+(n:Time)*j.M.P.lower ≤ t+j.M.P.lower ∧ (n < M → K+n ≤ 128 →
      (j.data x t).repair.age.on = (j.data x s).repair.age.on ∧
      M ≤ (j.data x t).marchWait.val+n ∧ (j.data x t).syncWait.val ≤ K+n) := by
  have big : 210 ≤ j.s.Q := (stages j.s).1
  have main : j.fundedAt x s t (fun n z => z.kind = .member ∧ z.repair.age.on+4*j.s.Q < j.s.U ∧
      (n < M → K+n ≤ 128 → z.repair.age.on = (j.data x s).repair.age.on ∧
        M ≤ z.marchWait.val+n ∧ z.syncWait.val ≤ K+n)) := by
    have inside : s ∈ Set.Icc s t := ⟨le_rfl,run.first⟩
    refine pay_calls _ run.first (fun u l h => run.tests u ⟨l.le,h⟩)
      ⟨run.live s inside,top s inside,fun _ _ => ⟨rfl,wait,meter⟩⟩
      (fun _ _ q => q.1.trans_ne (by decide)) ?_
    rintro b ab bt _ u _ _ _ follow n _ ⟨m,ty,old⟩
    have now := run.live b ⟨ab.le,bt⟩
    have tb := top b ⟨ab.le,bt⟩
    refine ⟨now,tb,fun nM nK => ?_⟩
    obtain ⟨age,cw,sy⟩ := old (by omega) (by omega)
    have one := LipCount.step follow m now
    change (j.data x u).marchWait.val ≤ (j.data x b).marchWait.val+1 at one
    have sync := LipCount.sync_step follow m now
    change (j.data x b).syncWait.val ≤ (j.data x u).syncWait.val+1 at sync
    refine ⟨?_,by omega,by omega⟩
    cases LipCount.turned follow m now with
    | stay h =>
      have := LipCount.val_shift h ty tb (by norm_num) (by norm_num)
      change ((j.data x b).repair.age.on:ℤ) = (j.data x u).repair.age.on+0 at this
      omega
    | rise _ _ due _ => change (j.data x u).marchWait.val = 1 at due; omega
    | pull _ _ paid _ _ =>
      have := LipCount.permitted_full m paid
      change (j.data x u).syncWait.val = 128 at this
      omega
  obtain ⟨n,cost,⟨_,_,c⟩,_⟩ := main
  exact ⟨n,cost,c⟩

/-- Without pulls, a column takes at most one step in 131 calls. -/
theorem one_rise (run : MemberRun j.A x s t)
    (top : ∀ w ∈ Set.Icc s t, (j.data x w).repair.age.on+4*j.s.Q < j.s.U)
    (zero : (j.data x s).syncWait.val = 0) :
    ∃ n : ℕ, s+(n:Time)*j.M.P.lower ≤ t+j.M.P.lower ∧ (n ≤ 128 →
      (j.data x t).repair.age.on ≤ (j.data x s).repair.age.on+1) := by
  have big : 210 ≤ j.s.Q := (stages j.s).1
  have main : j.fundedAt x s t (fun n z => z.kind = .member ∧ z.repair.age.on+4*j.s.Q < j.s.U ∧
      (n ≤ 128 → z.syncWait.val ≤ n ∧ (z.repair.age.on = (j.data x s).repair.age.on ∨
        z.repair.age.on = (j.data x s).repair.age.on+1 ∧ 132 ≤ z.marchWait.val+n))) := by
    have inside : s ∈ Set.Icc s t := ⟨le_rfl,run.first⟩
    refine pay_calls _ run.first (fun u l h => run.tests u ⟨l.le,h⟩)
      ⟨run.live s inside,top s inside,fun _ => ⟨zero.le,.inl rfl⟩⟩
      (fun _ _ q => q.1.trans_ne (by decide)) ?_
    rintro b ab bt _ u _ _ _ follow n _ ⟨m,ty,old⟩
    have now := run.live b ⟨ab.le,bt⟩
    have tb := top b ⟨ab.le,bt⟩
    refine ⟨now,tb,fun nK => ?_⟩
    obtain ⟨sy,cw⟩ := old (by omega)
    have one := LipCount.step follow m now
    change (j.data x u).marchWait.val ≤ (j.data x b).marchWait.val+1 at one
    have sync := LipCount.sync_step follow m now
    change (j.data x b).syncWait.val ≤ (j.data x u).syncWait.val+1 at sync
    refine ⟨by omega,?_⟩
    cases LipCount.turned follow m now with
    | stay h =>
      have := LipCount.val_shift h ty tb (by norm_num) (by norm_num)
      change ((j.data x b).repair.age.on:ℤ) = (j.data x u).repair.age.on+0 at this
      omega
    | rise h _ due full =>
      have := LipCount.val_shift h ty tb (by norm_num) (by norm_num)
      change ((j.data x b).repair.age.on:ℤ) = (j.data x u).repair.age.on+1 at this
      change (j.data x u).marchWait.val = 1 at due
      omega
    | pull _ _ paid _ _ =>
      have := LipCount.permitted_full m paid
      change (j.data x u).syncWait.val = 128 at this
      omega
  obtain ⟨n,cost,⟨_,_,c⟩,_⟩ := main
  refine ⟨n,cost,fun h => ?_⟩
  have := (c h).2
  omega

/-- The age drifts by at most one a call. -/
theorem slow_age (run : MemberRun j.A x s t)
    (top : ∀ w ∈ Set.Icc s t, (j.data x w).repair.age.on+4*j.s.Q < j.s.U) :
    ∃ n : ℕ, s+(n:Time)*j.M.P.lower ≤ t+j.M.P.lower ∧
      |((j.data x t).repair.age.on:ℤ)-(j.data x s).repair.age.on| ≤ n := by
  have big : 210 ≤ j.s.Q := (stages j.s).1
  have main : j.fundedAt x s t (fun n z => z.kind = .member ∧ z.repair.age.on+4*j.s.Q < j.s.U ∧
      |(z.repair.age.on:ℤ)-(j.data x s).repair.age.on| ≤ n) := by
    have inside : s ∈ Set.Icc s t := ⟨le_rfl,run.first⟩
    refine pay_calls _ run.first (fun u l h => run.tests u ⟨l.le,h⟩)
      ⟨run.live s inside,top s inside,by simp⟩ (fun _ _ q => q.1.trans_ne (by decide)) ?_
    rintro b ab bt _ u _ _ _ follow n _ ⟨m,ty,old⟩
    have now := run.live b ⟨ab.le,bt⟩
    have tb := top b ⟨ab.le,bt⟩
    refine ⟨now,tb,?_⟩
    have move : |((j.data x b).repair.age.on:ℤ)-(j.data x u).repair.age.on| ≤ 1 := by
      cases LipCount.turned follow m now with
      | stay h =>
        have := LipCount.val_shift h ty tb (by norm_num) (by norm_num)
        change ((j.data x b).repair.age.on:ℤ) = (j.data x u).repair.age.on+0 at this
        rw [this]; simp
      | rise h _ _ _ =>
        have := LipCount.val_shift h ty tb (by norm_num) (by norm_num)
        change ((j.data x b).repair.age.on:ℤ) = (j.data x u).repair.age.on+1 at this
        rw [this]; simp
      | pull h _ _ _ _ =>
        have sg : ∀ q : Bool, |sign q| = 1 := by intro q; cases q <;> simp [sign]
        have sz := sg (j.inputAt x u).center.2.raise
        have sz' := abs_le.mp sz.le
        have := LipCount.val_shift h ty tb (by linarith [sz'.1]) (by linarith [sz'.2])
        change ((j.data x b).repair.age.on:ℤ) = (j.data x u).repair.age.on+_ at this
        rw [this,add_sub_cancel_left]
        exact sz.le
    have tri := abs_sub_le ((j.data x b).repair.age.on:ℤ) ((j.data x u).repair.age.on:ℤ)
      ((j.data x s).repair.age.on:ℤ)
    push_cast
    linarith
  obtain ⟨n,cost,⟨_,_,c⟩,_⟩ := main
  exact ⟨n,cost,c⟩
end
end Gacs.Paper.Frontier.Stage
