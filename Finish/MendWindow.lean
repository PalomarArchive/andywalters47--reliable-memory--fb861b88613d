module

public import Finish.Healed
public import Gacs.Paper.S17.ShoulderTerm
public import Gacs.Paper.Frontier.WorkBandGate

/-! CLAUDE_1, 23 December 2026. §§16.4, 17.2, 20.2. A strike in a whole unmarked colony between Growing and the next
Compute is healed: the window starts twenty dwells before the strike and reads its clocks from the decision on. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [z : Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gap15
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open scoped Classical ENNReal
noncomputable section
variable {s : Level}

/-- Neither in the computation nor in the wait before Growing, up to n ages. -/
def idleAge (s : Level) (n x : ℕ) := x ≤ s.compute+n ∨ s.growing ≤ x+n

theorem widths (s : Level) (room : 400000000 ≤ s.plan.R) :
    s.compute+100000000*s.Q ≤ s.process ∧ s.process+400000000*s.Q ≤ s.growing ∧ s.growing+13*s.Q = s.U := by
  have h := WorkBand.compute s room
  have r := Wave.room s 0
  have eq : Wave.origin s 0 = s.compute+0*Eval.span s := rfl
  have third : Eval.span s = s.compute/3 := rfl
  refine ⟨by omega,?_,by unfold Level.U Level.stop; omega⟩
  have p := (Eleven.lengths s.plan (s.n+1)).2.2.1
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (room.trans (Nat.le_mul_of_pos_right _ p))) _

/-- Such an age is read well inside the late window. -/
theorem idle_on (l : Shift.late s) (room : 400000000 ≤ s.plan.R) (a : Age s) (h : idleAge s (12*s.Q) a.val) :
    2*s.Q ≤ a.on ∧ a.on+6*s.Q < s.U := by
  obtain ⟨one,two,three⟩ := widths s room
  have lt := a.isLt
  have back : z.back = s.U-1-s.process := l
  have q := (stages s).1
  rw [on_mod,back]
  rcases h with h|h
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  have eq : a.val+(s.U-1-s.process) = (a.val-s.process-1)+s.U := by omega
  rw [eq,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  omega

variable {p : Design} {δ : ℝ} {j : Stage p δ} {W : j.RecoveryWindow} {d : Time}

/-- The clock of a column read as a number. -/
def tick (j : Stage p δ) (x : ℤ) (k : ℕ) (t : Time) := (stateRow j.r j.h x t k).age.val

theorem late_input (l : Shift.late j.s) (f : funded j.s) (room : 400000000 ≤ j.s.plan.R)
    (quiet : unhurt j.s j.L j.h W.y W.u) (started : settleSpan j.s ≤ W.u)
    (hit : W.impact d) (lead : W.u+20*j.s.high = d) (stop : d+60000000*j.s.high < W.v)
    (rows : ∀ t ≤ W.u, W.u ≤ t+settleSpan j.s → Nineteen.cohort j.r j.h W.y t)
    (zone : ∀ t ≤ W.u, W.u ≤ t+settleSpan j.s → ∀ k < j.s.Q, idleAge j.s (9*j.s.Q) (tick j W.y k t))
    (calm : ∀ t ≤ W.u, W.u ≤ t+settleSpan j.s → ∀ k < j.s.Q, (stateRow j.r j.h W.y t k).doomed = false)
    (after : ∀ a, a+2*j.s.high = W.u → ∀ k < j.s.Q, ¬W.scar k → ∀ w ∈ Set.Icc a W.v,
      MemberRun j.A (Nineteen.place j.s W.y k) a w → (j.occupant (Nineteen.place j.s W.y k) w).doomed = false) :
    ∃ i a b, W.Urgent i d a b := by
  have inner (t) (tu : t ≤ W.u) (ut : W.u ≤ t+settleSpan j.s) (k) (on : k < j.s.Q) :=
    idle_on l room (stateRow j.r j.h W.y t k).age ((zone t tu ut k on).imp (fun h => h.trans (Nat.add_le_add_left (by omega) _))
      (fun h => h.trans (Nat.add_le_add_left (by omega) _)))
  have size := (stages j.s).1
  have last (n : ℕ) (h : n+6*j.s.Q < j.s.U) : n < j.s.U-1 := by omega
  have opening : W.Opening := {
    quiet := quiet
    row := fun t tu ut => by
      have row := rows t tu ut
      refine ⟨row.1,⟨row.1.1,fun k on => common_on (Thirteen.link_facts _ _ _ (row.1.1.2 k on)).1
        (last _ (inner t tu ut k (Nat.lt_of_succ_lt on)).2) (last _ (inner t tu ut (k+1) on).2)⟩,fun k on =>
        ⟨⟨(row.2 k on).1,.inr ⟨l,calm t tu ut k on⟩⟩,(row.2 k on).2⟩⟩
    young := fun i c t tu ut => (inner t tu ut i (Nat.lt_of_succ_lt c.inner.2)).2
    started := started }
  obtain ⟨a,eq⟩ := W.window_start opening
  obtain ⟨i,core,shield⟩ := W.select_patch room eq.ge
  have on : i < j.s.Q := Nat.lt_of_succ_lt core.inner.2
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have near (t) (at' : a ≤ t) : W.u ≤ t+settleSpan j.s :=
    (eq.ge.trans (add_le_add_left at' _)).trans (add_le_add_right two_settle t)
  have land : W.Landing i d a W.u := {
    near := eq
    starts := le_rfl
    drySide := (lt_add_of_pos_right _ (mul_pos (by norm_num) pos)).trans_eq lead
    room := lead.ge
    choice := .inl rfl
    base := fun _ h => W.initial_rows core opening eq h }
  have ud : W.u ≤ d := land.drySide.le
  have dd : d ≤ d+60000000*j.s.high := le_self_add
  -- the column of the strip keeps an idle age while its readings stay below the end
  have hold (t) (ut : W.u ≤ t) (td : t ≤ d+60000000*j.s.high) (early : ∀ w ∈ Set.Ico W.u t, j.belowAtOn W.y i w) :
      2*j.s.Q ≤ (stateRow j.r j.h W.y t i).age.on ∧ j.beforeEndOn W.y i t := by
    have strip := land.survives f core eq shield (t:=t) ⟨ut,td.trans stop.le⟩ td early
    obtain ⟨run,_⟩ := patch_readyOn (core.space.smaller (by decide : Twelve.reach ≤ 1000000000))
      (shield.sub (by decide) (le_self_add.trans eq.le) (td.trans stop.le)) ut
      (fun w h => ((strip w ⟨(le_self_add.trans eq.le).trans h.1,h.2⟩).1).shrink (by decide))
    have short : t ≤ W.u+((60000020:ℕ):Time)*j.s.high := by
      refine td.trans (le_of_eq ?_)
      rw [←lead,add_assoc,←add_mul]; norm_num
    have move := j.stored_drift run short (A:=tick j W.y i W.u) (B:=tick j W.y i t) rfl rfl
    have base := zone W.u le_rfl le_self_add i on
    have big : 100000000000 ≤ j.s.Q := core.size
    have top : tick j W.y i t < j.s.U := (stateRow j.r j.h W.y t i).age.isLt
    have top₀ : tick j W.y i W.u < j.s.U := (stateRow j.r j.h W.y W.u i).age.isLt
    obtain ⟨one,two,three⟩ := widths j.s room
    refine idle_on l room _ ?_
    change idleAge j.s (12*j.s.Q) (tick j W.y i t)
    unfold idleAge at base ⊢
    omega
  have safe (t) (h : t ∈ Set.Icc W.u (d+60000000*j.s.high)) : j.beforeEndOn W.y i t := by
    by_contra bad
    let P := fun c => (j.A.F c).age.on + 6*j.s.Q < j.s.U
    obtain ⟨w,uw,wt,_,out,pre⟩ := Seventeen.firstExit (P:=P) (x:=Nineteen.place j.s W.y i)
      j.ground.regular.right j.ground.regular.finite h.1 (opening.young i core W.u le_rfl le_self_add) bad
    exact out (hold w uw.le (wt.trans h.2) (fun v g => beforeEndOn.below (pre v g.1 g.2))).2
  have below (t) (h : t ∈ Set.Icc W.u (d+60000000*j.s.high)) := beforeEndOn.below (safe t h)
  have strip := land.survives f core eq shield (t:=d+60000000*j.s.high) ⟨ud.trans dd,stop.le⟩ le_rfl
    (fun w h => below w ⟨h.1,h.2.le⟩)
  refine ⟨i,a,W.u,⟨⟨core,hit,land,opening,stop,fun bad => (lt_irrefl _ bad).elim,
    W.after_impact hit le_rfl stop.le,fun w h => ⟨(strip w h).1,?_⟩⟩,safe,.inr fun w h => ?_,
    fun k on ok w h run => .inr ⟨l,after a eq k on ok w h run⟩,.inr l⟩⟩
  · rcases le_total w W.u with wu|uw
    · exact (land.base w ⟨h.1,wu⟩).2
    exact below w ⟨uw,h.2⟩
  rcases le_total w W.u with wu|uw
  · exact (inner w wu (near w h.1) i on).1
  exact (hold w uw h.2 (fun v g => below v ⟨g.1,(g.2.trans_le h.2).le⟩)).1

end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.late_input
