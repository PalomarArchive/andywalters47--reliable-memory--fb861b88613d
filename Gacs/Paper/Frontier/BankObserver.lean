module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.BankCopy

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Banks
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Stage Stage.Ballot
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3800
set_option maxHeartbeats 1100000

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {lo hi t v q : Time}
    {i k pivot : ℕ} {r : Fin 3}

open Loading.Serving Pulse Pulse.BusRun
open scoped Control
variable (b : Stretch j o lo hi pivot)
variable {d e n u z l : ℕ}
open Parity.Height Cycle.Deposit

open Live.Protection
variable {s : Level} {x : Ten.Input j.U.S}

theorem measured (P : Tower) (n : ℕ) (w : Block (P.floor n).S (P.lev n).Q)
    (i : ℕ) (on : i < (P.lev n).Q) :
    (Ribbon.sites P n w i).narrow = (Caller.bank P n (w ⟨i,on⟩)).narrow := by
  rw [Ribbon.sites,dite_eq_left on,Caller.narrow]

theorem observedRail (l : ℕ) :
    rail a j o t l = stripe a j l (plane j o t) := by
  let m : Plane := fun i =>
    (Ribbon.sites a.frame j.n (Nineteen.block j.s j.L j.h o t) i).narrow
  change stripe a j l m = _
  apply sameStripe a j
  intro i on bit
  exact congrFun (measured a.frame j.n (Nineteen.block j.s j.L j.h o t) i on) _

theorem printedRail (z : j.U.S) :
    Ribbon.encoded (p:=a.frame) (n:=j.n) a.scale (block j.s j.L j.h o t) z ↔
    stripe a j Slot.util (plane j o t) =
      (packet a j).code.encode (Ribbon.scalarInput j.s a.degree z) := by
  rw [← observedRail]
  have e : (packet a j).read (block j.s j.L j.h o t) = rail a j o t Slot.util := by
    change Header.read (checks j.s) (degree j.s a.degree) (RS.width (degree j.s a.degree))
      (Live.low Slot.util) (Live.high Slot.util) 0 (Ribbon.narrowRows (Ribbon.sites a.frame j.n (block j.s j.L j.h o t))) = _
    rw [Height.width j.s a.scale]
    rfl
  unfold Ribbon.encoded
  exact iff_of_eq (congrArg (· = (packet a j).code.encode (Ribbon.scalarInput j.s a.degree z)) e)

include b

theorem savedBallot (r : Fin 3) (dt : t ∈ Set.Icc lo hi)
    (av : Crossing.available a j o t) :
    rail a j o t (Slot.vote r.val) =
      stripe a j (Slot.vote r.val) (row a j o lo hi (leave j.s r)) := by
  rw [observedRail]
  apply sameStripe
  intro i on bit
  have m := av i on
  obtain ⟨bstart,bactive,btime,bcopy,bdormant,bread,bwait,bwrite,bend,bcombine,bfull,bpay,bpos⟩ := sequence j.s r
  have key : external (Slot.box (Slot.vote r.val) bit) ∧
      guardedPin (Slot.box (Slot.vote r.val) bit) := by
    unfold external guardedPin Slot.box Slot.vote
    cases bit <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
  exact underTally a j b on (freeKey key.2) (by omega) le_rfl
    (unbroken a j b on key.2 (by omega) le_rfl
      (fun y h => ⟨.inl key.1,untouched (some r) (some y) bit
        (fun e => terminal le_rfl h (Option.some.inj e))⟩))
    dt (by omega) (by omega)

theorem savedMark (dt : t ∈ Set.Icc lo hi) (av : Crossing.available a j o t) :
    rail a j o t markedSlot = stripe a j markedSlot (row a j o lo hi (Crossing.first j.s)) := by
  rw [observedRail]
  apply sameStripe
  intro i on bit
  have m := av i on
  have pos : guardedPin (Slot.box markedSlot bit) := by
    unfold guardedPin;cases bit <;> decide
  have seq := sequence j.s 2
  have d := distance j.s 2
  have endLast := seq.endTime
  exact underTally a j b on (freeKey pos) (by omega) le_rfl
    (unbroken a j b on pos (by omega) le_rfl
      (fun y h => ((sequence j.s y).endTime.not_gt h).elim)) dt m.1 (Nat.lt_succ_of_le m.2)

theorem bodyBank (arm : Crossing.received a j o lo hi false)
    (clean : j.proper x) (data : Two j o lo hi x)
    (dt : t ∈ Set.Icc lo hi) (av : Crossing.available a j o t) :
    rail a j o t markedSlot =
      (packet a j).code.encode (Cycle.Deposit.body a j (Finish.toss a j o lo hi,j.U.Tr x)) := by
  have p := firstHold a j b clean data
  have eq : group a j (bodyBit a j x) =
      Cycle.Deposit.body a j (Finish.toss a j o lo hi,j.U.Tr x) := by
    unfold group bodyBit Cycle.Deposit.body Ribbon.scalarInput Ribbon.scalarWord
    rfl
  rw [eq] at p
  refine (savedMark a j b dt av).trans ((sameStripe a j _ _ ?_).trans p)
  intro i on bit
  exact onBuffer a j b arm 2 false ((distance j.s 2).2.2.trans (sequence j.s 2).endTime)
    (sequence j.s 2).combine (fun _ => rfl) (fun h => by contradiction) on bit

#print axioms bodyBank

end
end Gacs.Paper.Frontier.WorkBand.Banks
