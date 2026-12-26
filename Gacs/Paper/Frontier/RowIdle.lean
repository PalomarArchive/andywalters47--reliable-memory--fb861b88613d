module

public import Gacs.Paper.Frontier.RowStep

/-! CLAUDE_1, 23 December 2026. §19.3. The calendar of the idle quarter of the first round. Eight slots, each a
recovery gap followed by one job. For each side three votes of the stored flag, then their local majority. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading.Adj
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section
open Fourteen Fifteen Stage Stage.Ballot
open Caller.Field WorkBand.Cycle WorkBand.Cycle.Legal Live.Recover

/-- One slot of the idle quarter: the recovery gap and the job. -/
def slotLong (s : Level) := (localVisit s 0).gap + (localVisit s 0).code
def flagStart (s : Level) (m : ℕ) := s.compute + (m*slotLong s + (localVisit s 0).gap)
def slotSide (m : ℕ) : Bool := decide (4 ≤ m)
def slotOut (m : ℕ) : ℕ := if m%4 = 3 then Slot.flag (slotSide m) else Slot.flagCheck (m%4)

def rowNeed (s : Level) (i m k : ℕ) : Need :=
  ⟨s,i,k,.adjacent (slotSide m),true,
    if m%4 = 3 then whole (Slot.flagCheck 0) else .adjacency (slotSide m),whole (slotOut m)⟩

variable {s : Level} {i m k d : ℕ}

theorem slotBudget (room : 400000000 ≤ s.plan.R) : 8*slotLong s ≤ Eval.unit s ∧ 0 < slotLong s := by
  have cost : 6*(localVisit s 0).legalPeriod+5*(localVisit s 0).code+6*s.Q ≤ Eval.unit s :=
    ((localVisit s 0).phase (paid 0 room)).1
  have pos := (Systematic.costs (localVisit s 0)).1
  refine ⟨le_trans ?_ cost,by unfold slotLong;omega⟩
  unfold slotLong Visit.legalPeriod
  omega

theorem slotOut_range (m : ℕ) : 22 ≤ slotOut m ∧ slotOut m ≤ 26 := by
  unfold slotOut
  split
  · unfold Slot.flag
    have := Bool.toNat_le (slotSide m)
    omega
  unfold Slot.flagCheck
  omega

theorem idleClock (start : s.compute ≤ d) (early : d < enter s) (i : ℕ) :
    (localVisit s i).compute (Live.clock s d) = (localVisit s i).flags (d-s.compute) := by
  have small : d-s.compute < s.compute/3 := by unfold enter Eval.unit Eval.span at early;omega
  have width : 0 < s.compute/3 := lt_of_le_of_lt (Nat.zero_le _) small
  have before : d < s.process := by
    have e : s.process = s.compute+s.compute := rfl
    unfold enter Eval.unit Eval.span at early;omega
  have rd : (Live.clock s d).round = 0 := Nat.div_eq_of_lt small
  have tick : (Live.clock s d).tick = d-s.compute := Nat.mod_eq_of_lt small
  have on : (Live.clock s d).computing = true := decide_eq_true ⟨start,before⟩
  rw [beforeEntry s i start early,on,rd,tick]
  simp

/-- The idle quarter ends well before Process. -/
theorem idleRoom (room : 400000000 ≤ s.plan.R) : enter s + 1 < s.process := by
  have cap := (interval s 0 room).2.2.1
  have size := (stages s).1
  unfold resetAge Wave.origin at cap
  simp only [Fin.val_zero,zero_mul,add_zero] at cap
  unfold enter
  omega

/-- Outside its own slots a voted rail is kept throughout the idle quarter. -/
theorem idleKeep (start : s.compute ≤ d) (early : d < enter s) (i : ℕ)
    (off : (d-s.compute)/slotLong s < 8 → k ≠ 2*slotOut ((d-s.compute)/slotLong s)) :
    sets ((localVisit s i).compute (Live.clock s d)) k .keep := by
  apply setsOfSilent
  rw [idleClock start early]
  unfold Visit.flags
  dsimp only
  change (d-s.compute)/((localVisit s i).gap+(localVisit s i).code) < 8 →
    k ≠ 2*slotOut ((d-s.compute)/((localVisit s i).gap+(localVisit s i).code)) at off
  generalize (d-s.compute)/((localVisit s i).gap+(localVisit s i).code) = n at off ⊢
  split
  · exact noJob
  next few =>
  replace off := off (not_le.mp few)
  split
  · exact noJob
  split
  next h =>
    rw [slotOut,ite_eq_left h] at off
    exact rowJob _ _ _ _ _ off
  next h =>
    rw [slotOut,ite_eq_right h] at off
    exact rowJob _ _ _ _ _ off

theorem flagsScheduled (room : 400000000 ≤ s.plan.R) (i : ℕ) (hm : m < 8) (hk : k < 347*s.Q)
    (at' : d = flagStart s m+k) :
    s.compute ≤ d ∧ d < enter s ∧ (d-s.compute)/slotLong s = m ∧
      (localVisit s i).compute (Live.clock s d) = {pending := some (rowNeed s i m k)} := by
  obtain ⟨total,pos⟩ := slotBudget (s:=s) room
  have code : (localVisit s 0).code = 347*s.Q := rfl
  have long : slotLong s = (localVisit s 0).gap+347*s.Q := rfl
  have last := Nat.mul_le_mul_right (slotLong s) (show m+1 ≤ 8 from hm)
  rw [Nat.succ_mul] at last
  have e : d-s.compute = ((localVisit s 0).gap+k)+m*slotLong s := by unfold flagStart at at';omega
  have start : s.compute ≤ d := by unfold flagStart at at';omega
  have early : d < enter s := by unfold enter;omega
  have small : (localVisit s 0).gap+k < slotLong s := by omega
  have q : (d-s.compute)/slotLong s = m := by
    rw [e,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt small,zero_add]
  have rem : (d-s.compute)%slotLong s = (localVisit s 0).gap+k := by
    rw [e,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt small]
  refine ⟨start,early,q,?_⟩
  rw [idleClock start early]
  unfold Visit.flags
  dsimp only
  have g : (localVisit s i).gap = (localVisit s 0).gap := rfl
  have l : (localVisit s i).gap+(localVisit s i).code = slotLong s := rfl
  rw [l,q,rem,g,ite_eq_right (by omega),ite_eq_right (by omega),Nat.add_sub_cancel_left]
  unfold rowNeed slotOut slotSide
  split <;> rfl

theorem setsOfRow (s : Level) (i m k : ℕ) :
    sets {pending := some (rowNeed s i m k)} (2*slotOut m) (RelayVote.operation (rowNeed s i m k)) := by
  let N := rowNeed s i m k
  have clean : ¬ Receiver.pending N := by
    intro h
    have q := h.1
    change (Scope.adjacent (slotSide m)).number = 0 at q
    cases slotSide m <;> simp [Scope.number] at q
  have other : N.scope.number ≠ 7 := by
    change (Scope.adjacent (slotSide m)).number ≠ 7
    cases slotSide m <;> decide
  have own : scalarJob N (Receiver.program N).narrow = RelayVote.write N := by
    change scalarJob N (Receiver.narrow N) = _
    rw [Receiver.narrow,ite_eq_right clean,ite_eq_right other]
    unfold N rowNeed
    cases slotSide m <;> rfl
  refine ⟨rfl,?_⟩
  intro o free
  have move : (scalarJob N (Receiver.program N).narrow).move (2*slotOut m) = none := by rw [own];rfl
  have action : (scalarJob N (Receiver.program N).narrow).action (2*slotOut m) = RelayVote.operation N := by
    rw [own]
    unfold RelayVote.write
    have pin : Systematic.pin N.output = 2*slotOut m := rfl
    rw [pin]
    simp [Orders.act]
  obtain ⟨x,y,z⟩ := free.mirror.row move
  exact ⟨x,y,z.trans action⟩

theorem voteOrder (s : Level) (i k : ℕ) (vote : m%4 ≠ 3) :
    RelayVote.operation (rowNeed s i m k) =
      RelayVote.gate s.Q i k (Live.Ribbon.adj (slotSide m)) (2*Slot.flagCheck (m%4)) := by
  have no : ¬ RelayVote.tallies (rowNeed s i m k) := by
    unfold RelayVote.tallies rowNeed
    rw [ite_eq_right vote]
    cases slotSide m <;> simp [Track.number]
  have low : ¬ 4 ≤ (rowNeed s i m k).output.number := by
    change ¬ 4 ≤ (0:ℕ)
    decide
  rw [RelayVote.operation,ite_eq_right no,RelayVote.rail,ite_eq_right low]
  unfold rowNeed slotOut
  rw [ite_eq_right vote,ite_eq_right vote]
  cases slotSide m <;> rfl

theorem tallyOrder (s : Level) (i k : ℕ) (tally : m%4 = 3) :
    RelayVote.operation (rowNeed s i m k) = RelayVote.ballot := by
  apply ite_eq_left
  unfold rowNeed
  rw [ite_eq_left tally]
  exact ⟨rfl,rfl⟩

end
end Gacs.Paper.Frontier.WorkBand.Loading.Adj
