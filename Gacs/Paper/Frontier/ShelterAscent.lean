module

public import Gacs.Paper.Frontier.ShelterBandGoal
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
public import Finish.Opening
public import Finish.On.PatchThaw
public import Finish.Plain

/-! Use the duration proof's protected column up to its first
approach to the terminal buffer. Anywhere the full row is missing
there is a real impact within the full §17.2 deadline. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
variable {D : Design} {δ : ℝ} {j : Stage D δ} (e : j.RecoveryWindow)
    {r k : Fin 3} {i : ℕ} {t v a b : Time}

/-- The record of the center line in the stored clock. -/
def paidAt (i : ℕ) (t : Time) :=
  j.Strip e.y i Twelve.reach t ∧ (stateRow j.r j.h e.y t i).age.val < j.s.U-1 ∧
    (¬members j.r j.h e.y t → ∃ v, e.impact v ∧ v ≤ t+3*j.s.high ∧ t ≤ v+60000000*j.s.high)

theorem paid_of_costed (h : e.costed i t) : paidAt e i t :=
  ⟨h.1.plain,h.2.1,fun bad => h.2.2 fun full => bad full.plain⟩

/-- The core remained a member, including during recovery. -/
structure Ascent (i : ℕ) (t : Time) : Prop where
  core : Core j.s i
  date : t ∈ Set.Icc e.u e.v
  life : MemberRun j.A (point j e.y i) e.u t
  measured : ∀ w ∈ Set.Icc e.u t, paidAt e i w
  start : heightAt j e.y i e.u + 4223 ≤ j.s.Q
  young : ∀ w ∈ Set.Ico e.u t, j.beforeEnd e.y i w
  summit : ¬j.beforeEnd e.y i t
  shield : ∃ z, z+2*j.s.high = e.u ∧ j.cleanStrip e.y i 1000000000 z e.v

theorem climb (room : 400000000 ≤ j.s.plan.R) (first : captures j.r j.h e.y e.u)
    (force : ∀ i, Core j.s i →
      (∀ t ∈ Set.Icc e.u e.v, (∀ w ∈ Set.Ico e.u t, j.belowAt e.y i w) →
        e.costed i t) →
      ∃ t ∈ Set.Icc e.u e.v, ¬j.belowAt e.y i t)
    (repair : e.recovery) : ∃ i t, Ascent e i t := by
  have opening := e.opening_of_capture first
  obtain ⟨z,eq⟩ := e.window_start opening
  obtain ⟨k,site,shield⟩ := e.select_patch room eq.ge
  have paid {u : Time} (h : u ∈ Set.Icc e.u e.v)
      (ready : ∀ w ∈ Set.Ico e.u u, j.beforeEndOn e.y k w) : e.costed k u := by
    apply e.costed_incident (Gap15.affordable room) _ site opening eq shield h
      (fun w g => (ready w g).below)
    intro w r s l g
    exact repair ⟨g,fun t date => ready t ⟨date.1,date.2.trans_lt l⟩,.inl rfl,e.unspread_still rfl _,.inl rfl⟩
  have late : ∃ w ∈ Set.Icc e.u e.v, ¬j.beforeEndOn e.y k w := by
    by_contra! allEarly
    have all (u : Time) (h : u ∈ Set.Icc e.u e.v) :=
      paid h (fun w d => allEarly w ⟨d.1,d.2.le.trans h.2⟩)
    obtain ⟨w,date,cut⟩ := force _ site (fun u h _ => all u h)
    exact cut (allEarly w date).below
  obtain ⟨w,date,beyond⟩ := late
  have early := site.young first.2.1.now.1 first.2.1.now.2
  have before : j.beforeEndOn e.y k e.u := by
    change (stateRow j.r j.h e.y e.u k).age.val+6*j.s.Q < j.s.U
    unfold Level.U Level.stop
    omega
  let P := fun c => (j.A.F c).age.on + 6*j.s.Q < j.s.U
  obtain ⟨t,ut,tw,_,finish,pre⟩ := Seventeen.firstExit (P:=P) (x:=point j e.y k)
    j.ground.regular.right j.ground.regular.finite date.1 before beyond
  have tv := tw.trans date.2
  have all (m : Time) (h : m ∈ Set.Icc e.u t) :=
    paid (u:=m) ⟨h.1,h.2.trans tv⟩ (fun l d => pre l d.1 (d.2.trans_le h.2))
  obtain ⟨live,_⟩ := patch_readyOn (site.space.smaller (by decide : Twelve.reach ≤ 1000000000))
    (shield.sub (by decide) (le_self_add.trans eq.le) tv) ut.le (fun m h => (all m h).1)
  exact ⟨k,t,site,⟨ut.le,tv⟩,live,fun m h => paid_of_costed e (all m h),early,fun l d => pre l d.1 d.2,finish,z,eq,shield⟩

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

