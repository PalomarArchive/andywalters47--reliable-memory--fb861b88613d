module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.GuardPrintGoal

/-! §20.2. On a struck execution, a certificate for the commanded
transition can be reconstructed by running the proved interpreter on
the physical initial workspace. The program input is the projected
logical argument. No equality to every corrupted scratch bit is claimed.
The committed output is demanded separately on the original history. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GuardPrint
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Pending Stage.Ballot WorkBand WorkBand.Cycle
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Control ENNReal Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1600000

variable (g : Goal) (j : Stage (Assembly.receiver.design g) g.val) (e : j.Task)

def replay (s : Shelter.Slice) (i : Ten.Input j.U.S)
    (home : i.center = fromRow j.r j.h e.x e.u) (clean : Ten.clean j.U.L i)
    (agree : j.U.Tr i = j.U.Tr (Shelter.arg g e s))
    (done : Twenty.finish j.r j.h e.x e.a e.v (Shelter.projected g e s)) :
    Twenty.Work (Assembly.receiver.design g).program (Assembly.receiver.frame g j.n)
      j.r j.h e.x e.a e.u e.v :=
  let p := (Assembly.receiver.design g).program
  let f := Assembly.receiver.frame g j.n
  let cfg := Assembly.receiver.uniformAt g j.n
  let row := (watch Assembly.receiver g e (Shelter.report g e s)).sample 0
  let result := Nine.runRules p.rules f.params (argument f i)
  ⟨i,home,clean,Shelter.projected g e s,
    ⟨row,result,Nine.interpret_strip ((Nine.computes_commutative ..).mpr cfg.1.1)
      (argument f i) f.time cfg.1.2 row,
      (congrArg f.project agree.symm).trans (cfg.2 i clean)⟩,done⟩

theorem physical : Physical := by
  intro g j e s init clock done wide
  have safe : protectedReads j.r j.h := fun _ _ =>
    Nineteen.transparent j.r j.h j.gridline j.ground.regular
      (j.guarded_handover (Assembly.receiver.room g) init)
  by_cases gate : Twenty.guarded j.r j.h e.x e.a true
  · obtain ⟨t,when,ports⟩ := wide gate
    obtain ⟨ut,tv⟩ := MailTime.earlyEnough g j e clock when
    have live : t ∈ Set.Ico e.u e.v := by
      have pos := (limits j.s.next).2.2.1
      exact ⟨ut.le,(lt_add_of_pos_right _ (by positivity : 0 < j.s.next.low/4)).trans_le tv⟩
    let i := MailTime.momentInput g j e t
    have home : i.center = fromRow j.r j.h e.x e.u :=
      (beforeNext j e live).trans e.before.2.2
    have same : j.U.Tr i = j.U.Tr (Shelter.arg g e s) :=
      j.rule_sees ports.symm
    let w := replay g j e s i home (MailTime.momentClean g j e live) same done
    refine ⟨⟨w,fun _ _ _ => ⟨t,ut,tv,MailTime.momentClean g j e live,rfl⟩⟩,fun _ => ⟨t,when.1,when.2,?_⟩⟩
    have cfg := Assembly.receiver.uniformAt g j.n
    exact Twenty.delivered j.r j.h e.x e.a e.v e.u j.gridline safe e.openAt e.event
      (Twenty.evaluation _ _ _ _ cfg.1 cfg.2 e.before w)
  exact ⟨⟨replay g j e s _ (Shelter.arg_center g e init s) (Shelter.proper g e s).1 rfl done,fun h => (gate h).elim⟩,
    fun h => (gate h).elim⟩
#print axioms physical

end
end Gacs.Paper.Frontier.GuardPrint


