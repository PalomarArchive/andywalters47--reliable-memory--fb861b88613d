module

public import Gacs.Paper.Frontier.ShelterPanel
public import Gacs.Paper.Frontier.ShelterSixProcess
public import Gacs.Paper.Frontier.WorkBandPassWord

/-! §§19–20. Both served Compute records must recover the same
three raw argument words. The home word at the original capture
and the separate adjacency tags are additional obligations. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

def WordsGoal : Prop :=
  ∀ (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    (s : Six.Schedule (completed e).window) {r k : Fin 3}
    (p : Record e r) (q : Record e k), fitsSix e s r p → fitsSix e s k q →
    r < k → ∀ y, p.before y = q.before y

def RangeGoal : Prop :=
  ∀ (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    (s : Six.Schedule (completed e).window) {r k : Fin 3}
    (p : Record e r) (q : Record e k), fitsSix e s r p → fitsSix e s k q →
    r < k → p.b < q.a ∧
      (j.RimStrip e.x p.a q.b s.pivot ∨
       (j.RimStrip e.x (s.ca 0) p.b s.pivot ∧
        ∀ w, smudge j.s j.L j.h e.x e.a w →
          p.b+3*j.s.high < w ∧ w+60000000*j.s.high < q.a))

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

