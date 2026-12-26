module

public import Debit22.Rent

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Debit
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


structure Mark (j : MachineStage g) (o x : ℤ) (u : Time) (k : ℕ) : Prop where
  home : belonging j.A o x u
  flag : (j.data x u).core.val.doomed = true
  edge : Stage.edgeAge (s:=j.s) k (j.data x u).core.val.age

/-- Count the actual loss, irrespective of its ordinary death price. -/
structure Loss (j : MachineStage g) (o : ℤ) (i : ℕ) (u v : Time) : Prop where
  site : i < j.s.Q
  read : PhysicalRead j.A (pitch j o i) u v
  home : belonging j.A o (pitch j o i) u
  gone : ¬Seventeen.member j.A (pitch j o i) v
  ending : Control.ending (j.readControl (pitch j o i) u)
  flag : (j.data (pitch j o i) u).core.val.doomed = true

theorem Loss.mark (h : Loss j o i u v) : Mark j o (pitch j o i) u 1 := by
  refine ⟨h.home,h.flag,?_⟩
  have eq : (j.data (pitch j o i) u).core.val.age.val = j.s.U-1 := h.ending.1
  unfold Stage.edgeAge
  omega

theorem Mark.change (m : Mark j o x v k) (eq : j.h x u = j.h x v) (count : k ≤ n) :
    Mark j o x u n := by
  have same : j.data x u = j.data x v := congrArg (fun h => (j.cell h).2) eq
  have origin : Twelve.origin x (j.data x v).core.val.toHead = o := m.home.1
  have state : (j.data x v).kind = .member := m.home.2
  refine ⟨⟨?_,?_⟩,by rw [same];exact m.flag,?_⟩
  · change Twelve.origin x (j.data x u).core.val.toHead = o
    rwa [same]
  · change (j.data x u).kind = .member
    rwa [same]
  rw [same]
  have prior := m.edge
  unfold Stage.edgeAge at prior ⊢
  omega

theorem Mark.pull (m : Mark j o x v k) (no : ¬ShortImport j o b)
    (early : b-2*j.s.high < v) (late : v ≤ b+80000000000000*halfRead j.s)
    (cap : k < Rent.reserve j.s) (read : PhysicalRead j.A x u v) : Mark j o x u (k+1) := by
  rcases Rent.actual read cap m.home.2 m.flag m.edge with gift|⟨mem,same,flag,edge⟩
  · have small : Phase.phase j x v ≤ Rent.reserve j.s := by
      have near := m.edge
      change min (j.data x v).core.val.age.val (j.s.U-(j.data x v).core.val.age.val) ≤ _
      unfold Stage.edgeAge at near
      omega
    obtain ⟨i,on,rfl⟩ := Cradle.Splice.spot m.home
    exact (no ⟨i,on,u,v,early,late,read,m.home,m.flag,small,gift⟩).elim
  refine ⟨⟨?_,mem⟩,flag,edge⟩
  change x - (j.data x u).core.val.addr.val*j.s.B = o
  rw [same]
  exact m.home.1

/-- Reverse the actual updates, retaining the old center when a read
came before the chosen lower endpoint. -/
theorem Mark.retreat (m : Mark j o x u 1) (no : ¬ShortImport j o b)
    (early : b-2*j.s.high ≤ l) (late : u ≤ b+70000000000000*halfRead j.s)
    (run : MemberRun j.A x l u) :
    ∃ k < Rent.reserve j.s, Mark j o x l k := by
  have size := Blank.room j
  have pos := Damage.positive j.s
  have start : b ≤ l+2*j.s.high := tsub_le_iff_right.mp early
  have span : u ≤ l+((80000000000000*j.s.Q:ℕ):Time)*j.s.high := by
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
    change _ ≤ l+80000000000000*halfRead j.s
    rify at size late pos start ⊢
    linarith only [size,late,pos,start]
  have endAt : u ≤ b+80000000000000*halfRead j.s :=
    late.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  obtain ⟨grid⟩ := PairGrid.build j.ground.regular.finite x x run.first
  have cap := j.grid_span run grid span
  have large : 1+grid.n < Rent.reserve j.s := by
    have width := stockWidth j
    unfold Rent.reserve
    omega
  have reverse (i : ℕ) (time : i ≤ grid.n) (k : ℕ) (lim : k+i < Rent.reserve j.s)
      (seen : Mark j o x (grid.date i) k) : Mark j o x (grid.date 0) (k+i) := by
    induction i generalizing k with
    | zero => exact seen
    | succ i ih =>
      rw [show k+i.succ = k+1+i by omega]
      refine ih (Nat.le_of_succ_le time) (k+1) (by omega) ?_
      by_cases same : j.A.h x (grid.date (i+1)) = j.A.h x (grid.date i)
      · exact seen.change same.symm (Nat.le_succ _)
      obtain ⟨z,read,equal⟩ := PairGrid.active (A:=j.A) grid run time same
      have first : l < grid.date (i+1) :=
        (grid.point (i:=i) (Nat.le_of_succ_le time)).1.trans_lt (grid.strict _ _ (Nat.lt_succ_self _) time)
      have last := (grid.point (i:=i+1) time).2.1
      exact (seen.pull no (early.trans_lt first) (last.trans endAt) (by omega) read).change equal.symm le_rfl
  refine ⟨_,large,?_⟩
  have result := reverse grid.n le_rfl 1 large (by rw [grid.last];exact m)
  rwa [grid.first] at result
end
end Gacs.Paper.Frontier.Cradle.Glass.Debit
