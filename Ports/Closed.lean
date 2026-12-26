module

public import Ports.Gapfull
public import Ports.Same
public import Gacs.Paper.Frontier.Rule23
public import Gacs.Paper.Frontier.Single23

/-! CLAUDE_1, 24 December 2026. **The field `portsIsland` without hypotheses.** The installed receiver follows the rule, the installed mail serves one
sample at one cell, and the gaps are filled. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access
open Stage Stage.Ballot Loading
open Cradle.Glass
set_option maxRecDepth 4600
set_option maxHeartbeats 800000

theorem rule_holds {g : Goal} (j : Stage (Assembly.receiver.design g) g.val) : Rule j := by
  intro x u mem young
  obtain ⟨view,tap,own,side,new⟩ := Own23.rule (Ribbon.receiver305 g) j x u mem young
  refine ⟨view,FiveEcho.recast tap,own,side,fun t date role => ?_⟩
  obtain ⟨raw,h⟩ := new t date role
  exact ⟨raw,h.trans (FiveEcho.select_same _ _ _ _ view tap raw).symm⟩

theorem single_holds {g : Goal} (j : Stage (Assembly.receiver.design g) g.val) : Single j := by
  constructor
  · intro k mine o y c gap m n L H l call at' r small cQ send land tests young hm cell dl after late long b seam
    have pos : 0 < Uniform.Live.margin j.s :=
      Nat.mul_pos j.s.plan.positive (Nat.lt_of_lt_of_le (by decide : 0 < 210) (stages j.s).1)
    exact Sample23.single_word (a:=Ribbon.receiver305 g) (j:=j) (k:=k) (mine:=mine) (o:=o) (y:=y)
      (m:=m) (c:=c) (gap:=gap) (n:=n) (L:=L) (H:=H) (l:=l) (call:=call) at'
      ⟨r.live,r.young,r.address,r.other,r.ink⟩ pos small cQ send land tests young hm
      ⟨cell.slot,cell.room,cell.young,cell.order,cell.first,cell.last,cell.strand,cell.phys,cell.role,cell.listens⟩
      dl after late long seam
  · intro e i n L H call cell on d row guards wait none
    exact Sample23.single_silent (a:=Ribbon.receiver305 g) (j:=j) (e:=e) (i:=i) (n:=n) (L:=L) (H:=H) (call:=call)
      ⟨cell.slot,cell.room,cell.young,cell.order,cell.first,cell.last,cell.strand,cell.phys,cell.role,cell.listens⟩
      on d row guards wait none

/-- **`portsIsland`.** -/
theorem ports_closed : ∀ g (j : Stage (Assembly.receiver.design g) g.val) (e : j.Task) (_wet : e.Struck) (init : j.startBirth),
    MailTime.seen g j →
    let w := WorkBand.Cycle.Shelter.select e GTargets.relight_bound init
      (WorkBand.Cycle.Shelter.canonical e GTargets.relight_bound init)
    Twenty.guarded j.r j.h e.x e.a true → Gated.Near e → WorkBand.Cycle.Shelter.door g e w :=
  ports_filled (fun _ j _ => rule_holds j) (fun _ j _ => single_holds j) (fun g j _ => filled g j)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.ports_closed
