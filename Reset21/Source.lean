module

public import Reset21.Pin
public import Barrier21.Watch
public import Renewal21.Grant
public import Gacs.Paper.S17.PriceAnimation

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Reset
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Gap15 Seventeen Seventeen.Locus
open Stage Stage.Doom WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Damage Barrier
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {s : Level}
    {a b c d h l p q r t u v w z : Time} {m n i k : ℕ} {e : j.New} {D : Bool}

/-- The old switch may be earlier than the start of the guard by an
arbitrary amount. The observation, in contrast, must be within H of z. -/
theorem source (j : MachineStage g) (o : ℤ) : ResetSource j o := by
  intro x z enough gap
  apply or_iff_not_imp_left.mpr
  intro clean
  obtain ⟨d,date⟩ := exists_add_of_le (show j.s.high ≤ z from
    (one_mul j.s.high).symm.le.trans ((mul_le_mul_of_nonneg_right
      (by norm_num : (1:Time) ≤ 3) zero_le).trans enough))
  rw [add_comm] at date
  have dz : d < z := date.symm ▸ lt_add_of_pos_right d (positive j.s)
  have ready : 2*j.s.high ≤ d := by
    rify at date enough ⊢;linarith only [date,enough]
  have quiet : Frontier.Quiet j.s j.L j.h x d z := by
    intro y near u after before bad
    refine clean ⟨y,u,near,?_,before,bad⟩
    rify at date after ⊢;linarith only [date,after]
  have absent (y : ℤ) (u : Time) (lo : d ≤ u) (hi : u < z) : ¬belonging j.A o y u := by
    apply gap.2 y u hi
    have size := huge j
    have pos := positive j.s
    rw [mul_assoc]
    change z ≤ u+600*halfRead j.s
    rify at date size pos lo ⊢;linarith only [date,size,pos,lo]
  have col := j.quiet_column quiet ready
  have rr := col.ground.regular.right
  have ff := col.ground.regular.finite
  obtain ⟨w,wd,act,oldAt,_⟩ := Thirteen.latest rr ff x d
  have bad : ¬memberLetter j.A o x (j.A.h x w) := by
    rw [←oldAt]
    exact absent x d le_rfl dz
  obtain ⟨p,q,_,sw,step,hi,_,kept⟩ :=
    enters rr ff (memberLetter j.A o x) act (wd.trans dz.le) bad gap.1
  have dq : d < q :=
    lt_of_not_ge fun back => absent x d le_rfl dz (kept d ⟨back,dz.le⟩)
  have atZ : q = z := hi.eq_or_lt.resolve_right fun early =>
    absent x q dq.le early (kept q ⟨le_rfl,hi⟩)
  subst q
  have guard := col.check z ⟨dz,le_rfl⟩ step.2.1
  have mem := gap.1
  have active : (atCell j.A ⟨x,z⟩).kind.live := by rw [mem.2];trivial
  have old : j.A.M.L.present (j.A.h x p) := by
    rcases prior_live j.A col.ground guard.1 active with ⟨zero,_⟩|⟨_,value,present⟩
    · exact False.elim ((zero_le.trans_lt dz).ne' zero)
    have prev : leftValue j.A.h x z (j.A.h x p) :=
      ⟨p,step.1,fun _ a₁ b₁ => throughout rr step a₁.le b₁⟩
    rwa [left_unique prev value]
  obtain ⟨t,pt,lag,soon,eq,call⟩ := observation col.ground.tests rr ff sw step old guard.2
  have tz := (lt_add_of_pos_right t (quarter_pos j.s)).trans_le lag
  have dt : d < t := lt_of_add_lt_add_right (date.ge.trans_lt soon)
  have held : holdsUntil j.A x t z := fun _ l₁ =>
    (throughout rr step (pt.le.trans l₁.1) l₁.2).trans eq.symm
  have table := j.table (funds j)
  have prior : (atCell j.A ⟨x,t⟩).kind.live := by
    by_contra inert
    rcases table.inward call held inert active (Or.inr mem.2) with birth|⟨side,grant⟩
    · have hb := birth.1
      rw [mem.2] at hb;contradiction
    have taken : Taken j.A x d z o t z side := ⟨dt,lag,le_rfl,soon,step.2.1,grant,kept⟩
    exact absent _ t dt.le tz (taken.parent table col)
  have motion := table.switch _ _ (Table.vertical call prior active)
  have no : (atCell j.A ⟨x,t⟩).kind ≠ .member := by
    intro same
    have fit : baseAt j.A ⟨x,t⟩ = baseAt j.A ⟨x,z⟩ := by
      by_contra diff
      obtain ⟨_,_,outer,_,_⟩ := changed_origin _ _ x active motion diff
      exact outer ((inner_iff x _).mp ((Twelve.placed x _ (j.legal_read x t)).1 same))
    exact absent x t dt.le tz ⟨fit.trans mem.1,same⟩
  refine ⟨?_,t,tz,soon,?_⟩
  · have same : atCell j.A ⟨x,t⟩ = atCell j.A ⟨x,p⟩ := congrArg (fun y => (j.A.F y).toCell) eq
    rw [same] at prior no
    obtain ⟨k,on,hx⟩ := Doom.aligned mem
    refine ⟨k,on,p,?_⟩
    rw [←hx]
    exact ⟨sw,step,mem,prior,no⟩
  have finish := motion.resolve_left (fun stay => no (stay.1.trans mem.2))
  change liveFinish (atCell j.A ⟨x,t⟩) (atCell j.A ⟨x,z⟩) at finish
  obtain ⟨age,_,addr,_⟩ := finish_survives finish active
  refine ⟨⟨p,sw,step,pt,eq⟩,lag,call,mem,?_,prior,no,age.ge⟩
  unfold Twelve.colony
  rw [← addr]
  exact mem.1

end
end Gacs.Paper.Frontier.Cradle.Glass.Reset
