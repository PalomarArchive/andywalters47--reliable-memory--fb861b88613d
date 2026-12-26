module

public import Mine.LipFrame
public import Gacs.Paper.S17.GateMeter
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

/-! A paid mark on an always linked line has its source on the inner side. A mark aimed outward would have
come hop by hop from further out, one height less each time, down to a height-1 mark whose source is a
disagreement with a linked neighbour. -/

@[expose] public section

namespace Gacs.Paper.Control
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open Eleven Twelve Thirteen Fourteen Seventeen
open scoped Classical
/-- One call: a paid mark aimed at a linked neighbour was passed on by that neighbour, itself paid. -/
theorem paid_from {s : Level} {i : Ten.Input (S s)} {z : D s} {dir : Bool} (step : Follows i z)
    (here : i.center.2.kind = .member) (now : z.kind = .member)
    (link : siblings (cells i).center ((cells i).side dir) dir) (pay : 0 < z.syncWait.val)
    (pt : points z.repair.frozen dir) :
    points ((cells i).side dir).frozen dir ∧
      Fourteen.height z.repair.frozen = Fourteen.height ((cells i).side dir).frozen+1 ∧
      0 < (i.side dir).2.syncWait.val := by
  have m := meter_write step now
  replace m : z.syncWait = syncClock i := (ite_eq_left now).symm.trans m
  have ok : Gate.eligible i (slots i) := by
    by_contra no
    rw [m,syncClock,Gate.clock,Gate.charge,ite_eq_right (by simpa using no)] at pay
    exact absurd pay (by decide)
  obtain ⟨_,same,_,v,aim,why⟩ := ok
  have pin : z.repair.frozen = (cells i).center.frozen :=
    ((step.freeze here (by rw [now]; trivial)).trans (by rw [←pinWrite_eq]; rfl)).trans same.symm
  rw [pin] at pt ⊢
  have e : v = dir := by
    unfold points at pt aim
    cases v <;> cases dir <;> simp at pt aim ⊢ <;> omega
  subst e
  rcases why with ⟨_,_,_,bad,_⟩|⟨got,size,_,more⟩
  · exact absurd (link_facts _ _ _ link).1 bad.2
  refine ⟨got.2.2,size,?_⟩
  change 0 < (meter (i.side v).2).val at more
  by_cases w : (i.side v).2.kind = .member
  · have eq : meter (i.side v).2 = (i.side v).2.syncWait := ite_eq_left w
    rwa [eq] at more
  have eq : meter (i.side v).2 = 0 := ite_eq_right w
  rw [eq] at more
  exact absurd more (by decide)
end Gacs.Paper.Control
namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Chain Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d}

theorem paid_home {c : ℕ → ℤ} {N : ℕ} {a X T : Time} {dir : Bool}
    (next : ∀ n, n < N → Gap15.near j.A (c n) dir = c (n+1)) (warm : a+2*j.s.high ≤ X)
    (run : ∀ n, n ≤ N → MemberRun j.A (c n) a T)
    (link : ∀ n, n < N → ∀ t ∈ Set.Icc a T,
      siblings (atCell j.A ⟨c n,t⟩) (atCell j.A ⟨c (n+1),t⟩) dir)
    (cold : ∀ n, n ≤ N → ∀ t ∈ Set.Icc a X, t ≤ T → (atCell j.A ⟨c n,t⟩).frozen.val = 0) :
    ∀ h n, n+h ≤ N → ∀ t ∈ Set.Icc a T, 0 < (j.data (c n) t).syncWait.val →
      points (atCell j.A ⟨c n,t⟩).frozen dir → Fourteen.height (atCell j.A ⟨c n,t⟩).frozen = h →
      False := by
  intro h
  induction h with
  | zero =>
    intro n _ t _ _ pt z
    unfold Fourteen.height at z
    unfold points at pt
    split_ifs at pt <;> omega
  | succ h ih =>
    intro n hn t ht pay pt size
    have late : a+2*j.s.high ≤ t := by
      by_contra! early
      have := cold n (by omega) t ⟨ht.1,early.le.trans warm⟩ ht.2
      unfold points at pt
      split_ifs at pt <;> omega
    obtain ⟨u,au,ut,_,call⟩ := ((run n (by omega)).until ht.1 ht.2).latest late
    have hu : u ∈ Set.Icc a T := ⟨au,ut.le.trans ht.2⟩
    have step := j.physical (atTime j.h u) (c n) _ call
    have here := (run n (by omega)).live u hu
    have now := (run n (by omega)).live t ht
    have peer := (run (n+1) (by omega)).live u hu
    have look := next n (by omega)
    obtain ⟨adj,side⟩ := j.contact_at (r:=dir) here (by rw [look]; exact peer) ((run n (by omega)).tests u hu)
    rw [look] at side
    have sib := link n (by omega) u hu
    have sib' : siblings (Control.cells (j.take (ports j.M.L (Ten.neighborhood j.M.L j.M.B
        (atTime j.h u) (c n))))).center ((Control.cells (j.take (ports j.M.L (Ten.neighborhood j.M.L
          j.M.B (atTime j.h u) (c n))))).side dir) dir := by
      have e := congrArg (fun q => q.2.repair.toCell) side
      have sib₂ := sib
      change _ = atCell j.A ⟨c (n+1),u⟩ at e
      rw [←e] at sib₂
      exact sib₂
    obtain ⟨aim,step₁,paid⟩ := Control.paid_from step here now sib' pay pt
    have e := congrArg (fun q => q.2) side
    change ((j.take _).side dir).2 = j.data (c (n+1)) u at e
    have e₀ : (Control.cells (j.take (ports j.M.L (Ten.neighborhood j.M.L j.M.B
        (atTime j.h u) (c n))))).side dir = (j.data (c (n+1)) u).repair.toCell :=
      congrArg (fun q => q.repair.toCell) e
    replace paid : 0 < (j.data (c (n+1)) u).syncWait.val := by
      have e₁ := congrArg (fun q => q.syncWait.val) e
      exact lt_of_lt_of_eq paid e₁
    rw [e₀] at aim step₁
    refine ih (n+1) (by omega) u hu paid aim ?_
    change Fourteen.height (j.data (c n) t).repair.frozen = h+1 at size
    change Fourteen.height (j.data (c n) t).repair.frozen = _ at step₁
    change Fourteen.height (j.data (c (n+1)) u).repair.frozen = h
    omega
end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.paid_home
