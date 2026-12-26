module

public import Onset22.Pin

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Dusk
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}
open Stage.Doom

open Shoulder (Pick)
open Spine.Passage.Chain

def Bulk (s : Level) (i : ℕ) :=
  1000 ≤ i ∧ i+1000 < s.Q ∧ (i+1100 ≤ s.Q/2 ∨ s.Q/2+1100 ≤ i)

/-- At any address, including the end and the middle, at most 2200
pitches separate the address from the nearer interior. -/
theorem near (j : MachineStage g) (site : i < j.s.Q) :
    ∃ k, Bulk j.s k ∧ k ≤ i+2200 ∧ i ≤ k+2200 := by
  have width := Debit.broadWidth j
  unfold Bulk
  by_cases left : i < 1000
  · exact ⟨1000,by omega⟩
  by_cases right : j.s.Q ≤ i+1000
  · exact ⟨j.s.Q-1001,by omega⟩
  by_cases out : i+1100 ≤ j.s.Q/2 ∨ j.s.Q/2+1100 ≤ i
  · exact ⟨i,by omega⟩
  exact ⟨j.s.Q/2+1100,by omega⟩

theorem ready (row : cohort j.r j.h o v)
    (hot : ∀ k, Bulk j.s k → j.s.Q ≤ 8*Phase.phase j (pitch j o k) v)
    (site : i < j.s.Q) (low : 5 * posAge j (pitch j o i) v ≤ j.s.Q) :
    members j.r j.h o v ∧ lowRow j.r j.h o v := by
  have width := Debit.broadWidth j
  have work : members j.r j.h o v := by
    refine ⟨row.1,⟨row.1.1,?_⟩,row.2⟩
    intro p on
    change p+1 < j.s.Q at on
    rcases (row.1.1.2 p on).2.2.1 with agree|cut
    · exact agree.1
    exfalso
    have cross : straddle (s:=j.s) (stateRow j.r j.h o v p) (stateRow j.r j.h o v (p+1)) := cut.crossing
    have atP : Stage.edgeAge (s:=j.s) 2 (stateRow j.r j.h o v p).age := by
      unfold straddle cutPair at cross
      unfold Stage.edgeAge
      omega
    obtain ⟨k,bulk,l,r⟩ := near j (i:=p) (by omega)
    have good := hot k bulk
    have paid := Debit.onRow (s:=j.s) (n:=2200) row.1 (i:=p) (by omega)
      (k:=k) (Nat.lt_of_le_of_lt (Nat.le_add_right _ 1000) bulk.2.1) atP l r
    change j.s.Q ≤ 8*min (stateRow j.r j.h o v k).age.val (j.s.U-(stateRow j.r j.h o v k).age.val) at good
    unfold Stage.edgeAge at paid
    omega
  refine ⟨work,?_⟩
  have mid : j.s.Q/2 < j.s.Q := by omega
  have close := pitch_distance (n:=j.s.Q/2+1) work.2.1 site _ mid (by omega) (by omega)
  change 5*(stateRow j.r j.h o v i).age.val ≤ j.s.Q at low
  change 4*(stateRow j.r j.h o v (j.s.Q/2)).age.val ≤ 3*j.s.Q
  omega

theorem found (row : ∀ v ∈ Set.Icc a (a+900000000001*j.s.high), cohort j.r j.h o v)
    (hot : ∀ v ∈ Set.Icc a (a+900000000001*j.s.high), ∀ k, Bulk j.s k → j.s.Q ≤ 8*Phase.phase j (pitch j o k) v)
    (site : i < j.s.Q)
    (low : ∀ v ∈ Set.Icc a (a+900000000001*j.s.high), 5 * posAge j (pitch j o i) v ≤ j.s.Q)
    (reserve : Nineteen.reserve j.s j.L j.h o (a+900000000001*j.s.high)) :
    ∃ p ∈ Set.Icc a (a+900000000001*j.s.high), candidate j.r j.h o p ∧ patient j.r j.h o p := by
  have good (v) (r : v ∈ Set.Icc a (a+900000000001*j.s.high)) :=
    ready (row v r) (hot v r) site (low v r)
  obtain ⟨k,early,late,cand,_⟩ := Stage.WindowCost.LiveWindow.stamp (j:=j)
    reserve (good _ ⟨le_self_add,le_rfl⟩).1
  have margin : a+settleSpan j.s ≤ k := by
    apply le_of_add_le_add_right
    refine le_trans ?_ late.le
    rw [add_assoc]
    refine add_le_add le_rfl ((add_le_add (settle_cap j.s) le_rfl).trans ?_)
    rw [←add_one_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  refine ⟨k,⟨le_self_add.trans margin,early⟩,cand,?_⟩
  intro h hk date
  exact good h ⟨le_of_add_le_add_right (margin.trans date),hk.trans early⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Dusk
