module

public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Frontier.HomeBandCircuit
public import Gacs.Paper.Uniform.LiveCallerPin

/-! §§14.8, 19.13 and 20.3. Three applications of the existing
color instruction on disjoint vote banks before a local vote.
In the isolated test, one scratch change at the first parity pulse
survived a single pass. No period or register has been added. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Rain
open Eleven Twelve Thirteen Template Parity Frontier
open scoped Classical
noncomputable section
set_option maxRecDepth 3800
set_option maxHeartbeats 1600000
open Access

def WiringGoal : Prop :=
  ∀ m (p : Access.Plan), Nonempty (Schedule m 142 (fun t =>
    Visit.proc (visit p t) (utility t.s.next) (current t).head (current t).old.votes.order))

def CostGoal : Prop :=
  (∀ (s : Level), 400000000 ≤ s.plan.R → s.process ≤ base s ∧
    base s + 8000*s.Q ≤ s.growing ∧ verdict s + 64*s.Q = base s + 1600*s.Q ∧
    (∀ i j : Fin 3, i < j → turn s i + 347*s.Q + 165*s.Q ≤ turn s j) ∧
    (∀ i : Fin 3, turn s i + 347*s.Q + 165*s.Q ≤ verdict s)) ∧
  (∀ (v : Visit) aux x w, due v x = false → Visit.proc v aux x w = v.previousProc aux x w) ∧
  (∀ (v : Visit) aux (x : Face) w, x.member = true → x.germ = false →
    Visit.proc v aux x w = v.previousProc aux x w) ∧
  (∀ (v : Visit) aux (x : Face) w, x.member = false → due v x = true →
    Visit.proc v aux x w = work v x.age)

def IssueGoal : Prop :=
  (∀ (s : Level), 400000000 ≤ s.plan.R → ∀ (i : Fin 3) {k : ℕ}, k < 512*s.Q →
    ∀ (v : Visit), v.s = s → ∀ a, clock s a = turn s i+k → work v a =
    v.work .color false .color (whole (Slot.vote i.val)) k) ∧
  (∀ (v : Visit) (k : ℕ), verdict v.s ≤ clock v.s k → work v k = poll)

def counted (x : Ten.Input View) (d : Bool) :=
  let y := fun j => x.center.old.narrow (Slot.box (Slot.vote j) d)
  Live.majority (y 0) (y 1) (y 2)

def cast (s : Level) (x : Ten.Input View) :=
  let w := poll.assign (Gacs.Paper.Uniform.Live.Deck23.lanesOf s (ports x View.card) {})
  weave x (Live.visible (Live.merge (mirror w) {}) (fun j => (x.side j).head.live))

def CastGoal : Prop :=
  ∀ s x d, cast s x (Slot.box Slot.util d) = counted x d

end
end Gacs.Paper.Uniform.Live.Rain

