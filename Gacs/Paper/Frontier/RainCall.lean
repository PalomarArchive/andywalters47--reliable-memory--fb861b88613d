module

public import Gacs.Paper.Uniform.LiveSame23
public import Gacs.Paper.Frontier.RainCallGoal

/-! §§14.8, 19.13. Neither the prior command nor the user fields affect either installed action on a non-member. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Ballot
open Eleven Twelve Thirteen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open scoped Classical
noncomputable section
set_option maxRecDepth 3600
set_option maxHeartbeats 1100000
variable {s : Level} {b : Bool} {i k t r n z : ℕ} {P : Tower}

variable {u : Fin 3}

variable {x : Ten.Input View}
theorem choice (big : 400000000 ≤ s.plan.R) (off : x.center.head.member = false)
    (live : x.center.head.live = true) (a : Rain.base s ≤ Rain.clock s x.center.head.age)
    (b : Rain.clock s x.center.head.age < Rain.base s+1600*s.Q) (aux : ℕ) :
    let v : Live.Visit := ⟨s,x.center.head.addr,305⟩
    v.issue aux x.center.head x.center.old.votes.order = Rain.work v x.center.head.age := by
  obtain ⟨lo,hi,_⟩ := Rain.cost.1 s big
  unfold Rain.clock at a b
  intro v
  have due : Rain.due v x.center.head = true := by
    rw [Rain.due,live,Bool.true_and]
    apply decide_eq_true
    change Rain.base s ≤ x.center.head.age ∧ x.center.head.age < Rain.base s + 8000*s.Q
    omega
  rw [Live.Visit.issue,ite_eq_left (show s.process ≤ x.center.head.age ∧
    x.center.head.age < s.growing by omega)]
  exact Rain.cost.2.2.2 v _ _ _ off due

theorem applyPass : SignedCall := by
  intro s big i u t x e ht aux cross adv
  let v : Live.Visit := ⟨s,x.center.head.addr,305⟩
  have mem := e.1
  have age := e.2.2.2
  have claim := Nat.mul_le_mul_right (Rain.width s) (show u.val+1 ≤ 3 from u.isLt)
  rw [Nat.succ_mul] at claim
  have a : Rain.base s ≤ Rain.clock s x.center.head.age ∧ Rain.clock s x.center.head.age < Rain.base s+1600*s.Q := by
    unfold Rain.turn Rain.width at age
    unfold Rain.width at claim
    omega
  let q : Need := ⟨s,x.center.head.addr,t,.color,false,.color,whole (Slot.vote u.val)⟩
  have act : v.issue aux x.center.head x.center.old.votes.order = {pending := some q} := by
    have z := choice big mem e.2.1 a.1 a.2 aux
    exact z.trans (Rain.issue.1 s big u ht v rfl _ age)
  have tag : (Emergence.program q).narrow = HomeBand.write q := by
    dsimp only [q,Emergence.program,Receiver.program,Receiver.narrow]
    exact ite_eq_right (fun h => (by decide : (7:ℕ) ≠ 0) h.1) |>.trans (ite_eq_left rfl)
  rw [Gacs.Paper.Uniform.Live.Deck23.issue_none _ _ _ _ _ _ _ mem]
  dsimp only [rawIssue]
  rw [show (Reading.guarded == Reading.guarded) = true from rfl,Gacs.Paper.Uniform.Live.Deck23.stage_none _ _ mem]
  simp only [Live.Protection.absent mem]
  unfold v at act
  rw [act]
  simp only [mem,Bool.false_eq_true,ite_false,Bool.and_false,carrying,id_eq,narrowRow,
    Option.map_some,Option.getD_some,tag]
  rfl

theorem applyVote : TallyCall := by
  intro s big x mem live start stop aux cross adv
  let v : Live.Visit := ⟨s,x.center.head.addr,305⟩
  have act := (choice big mem live (le_trans (Nat.le_add_right _ _) start) stop aux).trans
    (Rain.issue.2 v _ start)
  rw [Gacs.Paper.Uniform.Live.Deck23.issue_none _ _ _ _ _ _ _ mem]
  dsimp only [rawIssue]
  rw [show (Reading.guarded == Reading.guarded) = true from rfl,Gacs.Paper.Uniform.Live.Deck23.stage_none _ _ mem]
  simp only [Live.Protection.absent mem]
  rw [act]
  simp only [mem,Bool.false_eq_true,ite_false,Bool.and_false,carrying,narrowRow]
  rfl

end
end Gacs.Paper.Frontier.Cradle.Ballot



