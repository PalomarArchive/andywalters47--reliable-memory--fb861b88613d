module

public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Frontier.RelayDoor
public import Gacs.Paper.Frontier.WorkBandSealed

/-! §19.5. The act of one member read on one rail during Compute, and the calendar before the first pass. These
statements sit below the pass values, so both the clean and the damaged halves can use them. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {k : ℕ}

open Fourteen Fifteen
open Stage Stage.Ballot

namespace Cycle
open Stage.Pending Loading
open Live.Parity.Height Live.Recover
open scoped Control
open Systematic

def silentAt (decoder : Need → Live.Rows) (q : Live.Task) (k : ℕ) :=
  q.leg = none ∧ q.assign = id ∧
    quiet ((q.pending.map (fun u => scalarJob u (decoder u).narrow)).getD {}) k

variable {dec : Need → Live.Rows}

theorem noJob : silentAt dec blank k := ⟨rfl,rfl,⟨rfl,rfl⟩⟩

namespace Legal
variable {d : ℕ}
open Pulse Pulse.BusRun

def enter (s : Level) := s.compute + Eval.unit s

def moves (q : Live.Task) (o : Orders) :=
  narrowRow (q.assign o) ((q.pending.map Receiver.program).getD {}) q.pending

def sets (q : Live.Task) (k : ℕ) (cmd : Act) :=
  q.leg = none ∧ ∀ o, clearAt o k →
    (moves q o).put = none ∧ (moves q o).move k = none ∧ (moves q o).action k = cmd

theorem setsOfSilent {q : Live.Task} (free : silentAt Receiver.program q k) :
    sets q k .keep := by
  refine ⟨free.1,?_⟩
  intro o protectedSlot
  have off : Systematic.quiet ((q.pending.map
      (fun u => scalarJob u ((q.pending.map Receiver.program).getD {}).narrow)).getD {}) k := by
    have z := free.2.2
    cases e : q.pending <;> rw [e] at z <;> exact z
  unfold moves narrowRow
  rw [free.2.1,id_eq]
  obtain ⟨a,b,c⟩ := protectedSlot.mirror.row off.1
  exact ⟨a,b,c.trans off.2⟩

theorem assigned (I : Ten.Input View) (adv : Bool) (aux : ℕ)
    (mem : I.center.head.member = true) (past : s.compute ≤ I.center.head.age)
    (future : I.center.head.age+1 < s.process) (own : Pulse.own k)
    {cmd : Act}
    (uses : sets ((⟨s,I.center.head.addr,305⟩ : Live.Visit).compute
      (Live.clock s I.center.head.age)) k cmd) :
    (issueWith Receiver.program s ⟨.guarded,305,aux⟩ I false adv).mail.narrow k =
      actBit (Live.Caller.PulseIO.operand I) (I.center.old.narrow k) cmd := by
  let v : Live.Visit := ⟨s,I.center.head.addr,305⟩
  let q := v.compute (Live.clock s I.center.head.age)
  have eq : v.issue aux I.center.head I.center.old.votes.order = q := by
    rw [Visit.issue,ite_eq_right (by omega :
      ¬ (s.process ≤ I.center.head.age ∧ I.center.head.age < s.growing)),ite_eq_left mem]
  have close : (Live.clock s I.center.head.age).closing = false := decide_eq_false (by omega)
  have no : q.leg = none := uses.1
  have found := uses.2 _ (link s (Live.ports I View.card) own)
  have stored : Live.Ribbon.stored k = true := decide_eq_true (Or.inl (Pulse.bound own))
  rw [Gacs.Paper.Uniform.Live.Deck23.issue_late _ _ _ _ _ _ _ past]
  dsimp only [rawIssue]
  simp only [Live.Protection.before (show I.center.head.age < s.process by omega)]
  change Live.weave I (Live.visible (narrowRow _ _ _) _) k = _
  change (⟨s,I.center.head.addr,305⟩ : Live.Visit).issue aux I.center.head I.center.old.votes.order = q at eq
  simp only [eq,mem,ite_true,Live.hold,close,Bool.false_and,Bool.false_eq_true,ite_false,
    show (Reading.guarded == Reading.guarded) = true from rfl,Gacs.Paper.Uniform.Live.Deck23.stage_late _ _ past,no,carrying]
  change Live.weave I (Live.visible (moves q (Gacs.Paper.Uniform.Live.Deck23.lanesOf s (Live.ports I View.card) {})) _) k = _
  obtain ⟨e,m,a⟩ := found
  unfold q v
  simp [Live.weave,stored,Live.visible,e,m,a,Live.screened]
  congr 1
  funext x
  simp [Live.Caller.PulseIO.operand]

/-- The votes and the tallies of the idle quarter write only their own rails. -/
theorem rowJob {s : Level} (i t b : ℕ) (side : Bool) (r : Track) (off : k ≠ 2*b) :
    silentAt Receiver.program ((localVisit s i).work (.adjacent side) true r (whole b) t) k := by
  refine ⟨rfl,rfl,?_⟩
  let z : Need := ⟨s,i,t,.adjacent side,true,r,whole b⟩
  change Systematic.quiet (Receiver.narrow z) k
  have no : ¬ Receiver.pending z := by
    intro e; have h := e.1;cases side <;> contradiction
  have standard : z.scope.number ≠ 7 := by cases side <;> simp [z, Scope.number]
  have pin : k ≠ Systematic.pin z.output := off
  rw [Receiver.narrow,ite_eq_right no,ite_eq_right standard,RelayVote.direct]
  cases side <;> simp [z,Scope.number,RelayVote.write,Systematic.quiet,Orders.act,pin]

theorem flagsSilent {s : Level} (i t : ℕ) (off : ∀ b, 22 ≤ b → b ≤ 26 → k ≠ 2*b) :
    silentAt Receiver.program ((localVisit s i).flags t) k := by
  unfold Visit.flags
  dsimp only
  split
  · exact noJob
  split
  · exact noJob
  split
  · exact rowJob _ _ _ _ _ (off _ (by unfold Slot.flag;omega) (by
      unfold Slot.flag;have := Bool.toNat_le (decide (4 ≤ t/((localVisit s i).gap+(localVisit s i).code)));omega))
  exact rowJob _ _ _ _ _ (off _ (by unfold Slot.flagCheck;omega) (by unfold Slot.flagCheck;omega))

theorem beforeEntry (s : Level) (i : ℕ) (start : s.compute ≤ d)
    (early : d < enter s) :
    (localVisit s i).compute (Live.clock s d) =
      if (Live.clock s d).computing = false ∨ 3 ≤ (Live.clock s d).round then Live.blank
      else if (Live.clock s d).round = 0 then (localVisit s i).flags (Live.clock s d).tick
      else Live.blank := by
  have small : d-s.compute < s.compute/3 := by unfold enter Eval.unit Eval.span at early;omega
  have low : d-s.compute < s.compute/3/4 := by unfold enter Eval.unit Eval.span at early;omega
  rw [Visit.compute]
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq]
  split
  · rfl
  rw [ite_eq_left (show (Live.clock s d).tick < (Live.clock s d).unit by
    change (d-s.compute)%(s.compute/3) < s.compute/3/4
    rw [Nat.mod_eq_of_lt small];exact low)]

theorem entrySilent (s : Level) (i : ℕ) (start : s.compute ≤ d)
    (early : d < enter s) (off : ∀ b, 22 ≤ b → b ≤ 26 → k ≠ 2*b) :
    silentAt Receiver.program ((localVisit s i).compute (Live.clock s d)) k := by
  rw [beforeEntry s i start early]
  split
  · exact noJob
  split
  · exact flagsSilent i _ off
  exact noJob

end Legal
end Cycle

end
end Gacs.Paper.Frontier.WorkBand
