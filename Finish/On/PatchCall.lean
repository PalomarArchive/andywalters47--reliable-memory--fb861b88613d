module

public import Gacs.Paper.S17.PatchCall
public import Finish.RowOn
public import Finish.On.WholeCall
public import Finish.On.PatchHeight

/-! CLAUDE_1, 23 December 2026. PatchCall with the clocks read in the present window. -/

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
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

/-- A complete interior view gives the very two ports
consulted by the real member writer. -/
theorem StripOn.realPorts (q : j.StripOn x i (m+1) t) (z : inside j.s i (m+1))
    (on : around i m k) (ok : guard j.M j.h (Nineteen.place j.s x k) t true) :
    innerPortsOn (j.take (ports j.M.L (Ten.neighborhood j.M.L j.M.B (atTime j.h t)
      (Nineteen.place j.s x k)))) := by
  let a := j.take (ports j.M.L (Ten.neighborhood j.M.L j.M.B (atTime j.h t)
    (Nineteen.place j.s x k)))
  refine ⟨q.quiet k (on.weaken (Nat.le_succ _)),fun r => ?_⟩
  obtain ⟨other,sib,one⟩ := q.sides z on r
  have see : a.adjacent r ∧ a.side r = j.cell (j.h (near j.A (Nineteen.place j.s x k) r) t) :=
    j.contact_on sib.2.2.2.1 (q.life k (on.weaken (Nat.le_succ _))) other ok
  refine Or.inr ⟨⟨see.1,?_⟩,?_,?_⟩
  · change siblings _ ((Control.actor (a.side r)).toCell) r
    rw [see.2]
    exact sib
  · change (a.side r).2.kind = _
    rw [see.2]
    exact other
  change commonOn _ ((Control.actor (a.side r)).toCell) ∧ serene ((Control.actor (a.side r)).toCell)
  rw [see.2]
  exact one

/-- The first threatened switch still reads the earlier wider
strip. This includes a command queued before the current slice
began and any number of repeated harmless calls. -/
theorem strip_step_boundOn {cap : ℕ} (z : inside j.s i (m+1)) (on : around i m k)
    (warm : a+2*j.M.P.upper ≤ b)
    (old : ∀ w ∈ Set.Icc a b, j.StripOn x i (m+1) w)
    (before : ∀ w ∈ Set.Icc a b, (stateRow j.r j.h x w k).age.on + 1 < j.s.U-1 ∧
      (stateRow j.r j.h x w k).age.on + 1 ≤ cap)
    (clean : j.cleanStrip x i (m+1) a t)
    (bt : b < t) (cost : t ≤ b+j.M.P.lower/4) :
    member j.A (Nineteen.place j.s x k) t ∧
      (stateRow j.r j.h x t k).age.on < j.s.U-1 ∧
      (stateRow j.r j.h x t k).age.on ≤ cap ∧ serene (stateRow j.r j.h x t k) := by
  let y := Nineteen.place j.s x k
  let P := fun u => (j.A.F u).kind = .member ∧ (j.A.F u).age.on < j.s.U-1 ∧
    (j.A.F u).age.on ≤ cap ∧ serene (j.A.F u).toCell
  have h := on.weaken (Nat.le_succ _)
  have ready (w : Time) (g : w ∈ Set.Icc a b) : P (j.h y w) :=
    ⟨(old _ g).life k h,lt_trans (Nat.lt_succ_self _) (before _ g).1,
      (Nat.le_succ _).trans (before _ g).2,(old _ g).quiet k h⟩
  have start : a+j.M.P.upper ≤ b := le_trans
    (by rw [two_mul];exact add_le_add_right le_self_add _) warm
  have ab := le_self_add.trans start
  change P (j.h y t)
  by_contra lost
  obtain ⟨v,bv,vt,flip,no,still⟩ := firstExit (x:=y) (P:=P)
    j.ground.regular.right j.ground.regular.finite bt.le (ready b ⟨ab,le_rfl⟩) lost
  obtain ⟨s,seen,step,_⟩ := Thirteen.prior j.ground.regular.finite (zero_le.trans_lt bv) flip
  have was : P (j.h y s) := by
    rcases le_total b s with l|l
    · exact still _ l step.1
    change P (j.A.h y s)
    rw [←throughout j.ground.regular.right step l bv]
    exact ready b ⟨ab,le_rfl⟩
  have active : (j.A.F (j.h y s)).kind.live := by rw [was.1];trivial
  obtain ⟨u,_,lag,time,_,read⟩ := Fourteen.observation j.ground.tests j.ground.regular.right
    j.ground.regular.finite seen step (j.ground.letters _ active).1
      (clean k h v ⟨ab.trans bv.le,vt⟩)
  have us : u ∈ Set.Icc a b :=
    ⟨(lt_of_add_lt_add_right ((start.trans bv.le).trans_lt time)).le,
      le_of_add_le_add_right (lag.trans (vt.trans cost))⟩
  have stays := covered_stays (j.physical (atTime j.h u) y _ read)
    (ready u us).1 ((old _ us).realPorts z on (clean k h u ⟨us.1,us.2.trans bt.le⟩))
    (ready u us).2.1
  have w := j.whole_writeOn (j.physical (atTime j.h u) y _ read)
    (ready u us).1 ((old _ us).realPorts z on (clean k h u ⟨us.1,us.2.trans bt.le⟩))
    (ready u us).2.1
  exact no ⟨w.1,w.2.trans_lt (before u us).1,w.2.trans (before u us).2,stays.2⟩

/-- The first threatened switch still reads the earlier wider
strip. This includes a command queued before the current slice
began and any number of repeated harmless calls. -/
theorem strip_stepOn (z : inside j.s i (m+1)) (on : around i m k)
    (warm : a+2*j.M.P.upper ≤ b)
    (old : ∀ w ∈ Set.Icc a b, j.StripOn x i (m+1) w)
    (before : ∀ w ∈ Set.Icc a b, j.belowAtOn x i w)
    (clean : j.cleanStrip x i (m+1) a t)
    (bt : b < t) (cost : t ≤ b+j.M.P.lower/4) :
    member j.A (Nineteen.place j.s x k) t ∧
      (stateRow j.r j.h x t k).age.on < j.s.U-1 := by
  have ready (w : Time) (h : w ∈ Set.Icc a b) :=
    (old w h).before z (on.weaken (Nat.le_succ _)) (before _ h)
  have high := strip_step_boundOn (cap:=j.s.U-1) z on warm old
    (fun w h => ⟨ready _ h,(ready _ h).le⟩) clean bt cost
  exact ⟨high.1,high.2.1⟩

end Stage

end
end Gacs.Paper.Frontier
