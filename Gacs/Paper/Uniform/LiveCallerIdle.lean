module

public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Uniform.LiveScalarReset
public import Gacs.Paper.Uniform.LiveRest
public import Gacs.Paper.Uniform.LiveBill

/-! §§18–19.12. The scalar transfer is a direct property of the common switch, even at the base where there is no preceding interpreter. No hypothesis about the call's old operand banks, its physical work tape, or its neighboring clock phase. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Caller
open Twelve Thirteen Seventeen Template Systematic
open scoped Classical Template.Eval Control
noncomputable section
variable {s : Level} {p : Access.Plan} {i : Ten.Input View}


def route (s : Level) (i : Ten.Input View) :=
  Gacs.Paper.Uniform.Live.Deck23.stage s i

def copyLane (i : Ten.Input View) (o : Orders) :=
  weave i (visible (merge (mirror o) {}) (fun j => (i.side j).head.live))

variable (cfg : Live.Config) (mode : cfg.mode = .guarded) (member : i.center.head.member = true)
    (rest : Rest.idleAge s i.center.head.age)
include mode member rest

theorem idle (fee : calendarFee cfg.setup ≤ s.plan.R) (run : Need → Rows) (last march : Bool) {same : Bool}
    (k : ℕ) (slot : k < 4 ∨ (8 ≤ k ∧ k < 10) ∨ 19 ≤ k) :
    (issueWith run s cfg i last march same).mail.narrow k =
      copyLane i (if last then finish (route s i) else route s i) k := by
  rw [Gacs.Paper.Uniform.Live.Deck23.issue_other _ _ _ _ _ _ _ _ slot]
  apply congrFun
  let v : Visit := ⟨s,i.center.head.addr,cfg.setup⟩
  let c := clock s i.center.head.age
  have b := stages s
  unfold Rest.idleAge at rest
  have charge : ¬(s.process ≤ i.center.head.age ∧ i.center.head.age < s.growing) := by omega
  have no : c.computing = false := decide_eq_false (by omega)
  have no' : c.closing = false := decide_eq_false (by omega)
  have off : v.issue cfg.upperUtility i.center.head i.center.old.votes.order = blank := by
    change (if s.process ≤ i.center.head.age ∧ i.center.head.age < s.growing then _
        else if i.center.head.member then v.compute c else blank) = _
    rw [ite_eq_right charge,ite_eq_left member,Visit.compute,no]
    rfl
  change (clock s i.center.head.age).closing = false at no'
  have fits := v.inTime fee
  have active : ¬(Protection.begin v ≤ i.center.head.age ∧ i.center.head.age < Protection.endAt v) := by
    change s.process + _ ≤ s.growing at fits
    unfold Protection.endAt Protection.cut Protection.begin
    unfold Visit.total at fits
    change ¬(s.process + _ ≤ _ ∧ _ < s.process + _ + _)
    omega
  dsimp only [rawIssue]
  rw [off]
  rw [Protection.route,ite_eq_right (by
    rw [Bool.and_eq_true,decide_eq_true_eq]
    exact fun h => active h.2)]
  simp only [mode,show (Reading.guarded == Reading.guarded) = true from rfl,member,ite_true,blank,carrying,hold,no',Bool.false_eq_true,ite_false,
    Bool.and_true]
  rfl


end
end Gacs.Paper.Uniform.Live.Caller

