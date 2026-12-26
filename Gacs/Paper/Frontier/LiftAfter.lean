module

public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Frontier.LiftLanding
public import Gacs.Paper.Uniform.LiveMailBanks

/-! §19.13 to §19.5. Both issued utility bits survive every early
member call, including arbitrary old queues and newly arrived data.
Before Compute no instruction is issued to a utility box. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Start.LiftSlot
open Twelve Thirteen Gacs.Paper.Uniform Live Live.Parity
open Strong (Word)
open scoped Classical
noncomputable section
variable {s : Level} {t i n r : ℕ} {b : Bool}
open Ribbon Height
set_option maxRecDepth 3200
set_option maxHeartbeats 900000
open Systematic Live.Recover

theorem watched (d : Bool) : Systematic.watch (Slot.box Slot.util d) := by
  cases d <;> unfold Systematic.watch <;> decide

theorem spare (o : Orders) (x : Ten.Input View) (d : Bool)
    (q : quiet o (Slot.box Slot.util d)) :
    weave x (Live.visible (Live.merge (mirror o) {})
      (fun j => (x.side j).head.live)) (Slot.box Slot.util d) =
       x.center.old.narrow (Slot.box Slot.util d) := by
  have h := (watched d).stored
  simp only [weave,Live.visible,Live.merge,mirror,q.1,q.2,ite_self,Option.filter_none]
  simp [h,actBit,screen]

theorem fresh (cfg : Live.Config) (x : Ten.Input View) (adv : Bool)
    (mode : cfg.mode = .guarded) (mem : x.center.head.member = true)
    (young : x.center.head.age < s.compute) (d : Bool) :
    (issueWith Emergence.program s cfg x false adv).mail.narrow (Slot.box Slot.util d) =
      x.center.old.narrow (Slot.box Slot.util d) := by
  let v : Visit := ⟨s,x.center.head.addr,cfg.setup⟩
  have hd : ¬ (s.process ≤ x.center.head.age ∧ x.center.head.age < s.growing) :=
    fun h => (young.trans (stages s).2.2.1).not_ge h.1
  have no : v.issue cfg.upperUtility x.center.head x.center.old.votes.order = Live.blank := by
    rw [Visit.issue,ite_eq_right hd,ite_eq_left mem,Visit.compute]
    exact ite_eq_left (by simp [Live.clock,v,young.not_ge])
  have a : ∀ j, Slot.util ≠ Slot.retrieved j := by intro j;cases j <;> decide
  have b : ∀ j, Slot.util ≠ Slot.received j := by intro j;cases j <;> decide
  let o := Gacs.Paper.Uniform.Live.Deck23.stage s x
  have free : quiet o (Slot.box Slot.util d) :=
    Prod.mk.inj (Gacs.Paper.Uniform.Live.Deck23.stage_spared _ _ Slot.util d (by decide) a b)
  dsimp only [v] at no
  have early : x.center.head.age < s.process := young.trans_le (stages s).2.2.1.le
  rw [Gacs.Paper.Uniform.Live.Deck23.issue_other _ _ _ _ _ _ _ _ (.inl (by cases d <;> decide))]
  dsimp only [rawIssue]
  rw [no]
  simp only [mem,mode,show (Reading.guarded == Reading.guarded) = true from rfl,ite_true,Bool.false_and,Bool.false_eq_true,ite_false,Live.blank,carrying,id_eq,
    Live.Protection.before early]
  exact spare _ x d (free.hold (watched d) s _)
end
end Gacs.Paper.Frontier.Start.LiftSlot
