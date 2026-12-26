module

public import Gacs.Paper.Frontier.BankMounted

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

variable {s : Level}
def watched (k : ℕ) := (10 ≤ k ∧ k < 16) ∨ (110 ≤ k ∧ k < 112)
theorem watching (c : Option (Fin 3)) (bit : Bool) : watched (Slot.box (slot c) bit) := by
  cases c with
  | none => cases bit <;> unfold watched <;> decide
  | some r => unfold watched slot Slot.box Slot.vote;cases bit <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

theorem decodeSafe (i t : ℕ) (key : watched k)
    (src : l < 30) (dst : 8 ≤ n ∧ n < 30) :
    clearAt (order (some ⟨s,i,t,.complement,true,whole l,whole n⟩)) k := by
  change clearAt (Recover.Receiver.program ⟨s,i,t,.complement,true,whole l,whole n⟩).narrow k
  apply Recover.Receiver.quietOrderAt
  · exact ⟨rfl,rfl,src,dst.2⟩
  · unfold watched at key;unfold Recover.Tree.Reserved;omega
  change k ≠ 2*n
  unfold watched at key;omega

theorem adjacentSafe (i t : ℕ) (dir : Bool) (key : watched k) :
    clearAt (order (some ⟨s,i,t,.adjacent dir,true,.adjacency dir,.adjArgument dir⟩)) k := by
  let u : Need := ⟨s,i,t,.adjacent dir,true,.adjacency dir,.adjArgument dir⟩
  have q : order (some u) = RelayVote.write u := by
    cases dir <;> simp [u,order,scalarJob,Recover.Receiver.program,Recover.Receiver.narrow,
      Recover.Receiver.pending,RelayVote.direct,Scope.number]
  change clearAt (order (some u)) k
  rw [q]
  have neq : k ≠ Live.Ribbon.arg dir := by
    unfold watched at key;cases dir <;> simp [Live.Ribbon.arg] <;> omega
  have out : Systematic.pin u.output = Live.Ribbon.arg dir := by cases dir <;> rfl
  have miss : ¬ k = Systematic.pin u.output := by rw [out];exact neq
  exact ⟨rfl,rfl,ite_eq_right miss⟩

def plainAt (x : Live.Task) (k : ℕ) :=
  ∃ p, x = {pending := p} ∧ clearAt (order p) k

theorem vacant : plainAt blank k := ⟨none,rfl,rfl,rfl,rfl⟩

theorem prepareSafe (i t r : ℕ) (key : watched k) (nr : r ≠ 0) :
    plainAt ((visit s i).prepare r t) k := by
  rw [Visit.prepare]
  simp only [Bool.and_eq_true,beq_iff_eq,nr,false_and,ite_false]
  split
  · exact ⟨_,rfl,decodeSafe _ _ key (by exact (by decide : Slot.util < 30))
      (by exact (by decide : 8 ≤ Slot.arg 1 ∧ Slot.arg 1 < 30))⟩
  split
  · exact vacant
  split
  · refine ⟨_,rfl,decodeSafe _ _ key ?_ ?_⟩
    · unfold Slot.retrieved;have h (x : Bool) : x.toNat ≤ 1 := by cases x <;> decide
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (h _) _) (by decide : 2+1 < 30)
    split <;> decide
  exact ⟨_,rfl,adjacentSafe _ _ _ key⟩

theorem untouched (c y : Option (Fin 3)) (bit : Bool) (diff : c ≠ y) :
    Warp.away (Slot.box (slot c) bit) (slot y) := by
  have neq : slot c ≠ slot y := by
    cases c <;> cases y <;> simp only [slot,Slot.vote,drawSlot,Slot.work] at * <;> grind
  have k := watching c bit
  unfold watched at k
  unfold Warp.away Live.low Live.high Systematic.relay Slot.work
  cases bit <;> simp only [Slot.box,Bool.toNat_true,Bool.toNat_false] at * <;> omega

theorem skip (i t : ℕ) (c y : Option (Fin 3)) (bit : Bool)
    (ok : Height.Scale s.plan n) (on : i < s.Q) (diff : c ≠ y) :
    clearAt (order (some (command s i t y))) (Slot.box (slot c) bit) := by
  have away := untouched c y bit diff
  rw [issued]
  apply Warp.silentOn ok on (slotBound _) t away
  exact (Warp.prepared _ (by cases y <;> exact away)).2

end
end Gacs.Paper.Frontier.WorkBand.Banks
