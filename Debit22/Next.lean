module

public import Debit22.Stock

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


structure Restart (j : MachineStage g) (o : ℤ) (i : ℕ) (u v : Time) : Prop where
  loss : Loss j o i u v
  rows : ∀ h, h ≤ u → u ≤ h+10*j.s.high → Nineteen.cohort j.r j.h o h

theorem priorEight (run : MemberRun j.A x a b) (span : b ≤ a+8*j.s.high) :
    Phase.phase j x a ≤ Phase.phase j x b + 18 := by
  obtain ⟨grid⟩ := PairGrid.build j.ground.regular.finite x x run.first
  have cap := j.grid_span run grid (n:=8) (by simpa using span)
  let p (i : ℕ) := Phase.phase j x (grid.date i)
  have back (i : ℕ) (l : i ≤ grid.n) : p 0 ≤ p i + i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      have prev := ih (Nat.le_of_succ_le l)
      have next : p i ≤ p (i+1) + 1 := Phase.backwards (j.pin_step run grid l)
      omega
  have fin := back grid.n le_rfl
  simp only [p,grid.first,grid.last] at fin
  omega


/-- Transport an edge age by the actual distance between two indices,
including when they belong to different sides of a split. -/
theorem onRow {s : Level} {cells : ℕ → Cell s} {m : ℕ} (row : Thirteen.full cells)
    (lo : i < s.Q) (hi : k < s.Q) (edge : Stage.edgeAge m (cells i).age)
    (left : k ≤ i+n) (right : i ≤ k+n) : Stage.edgeAge (m+n) (cells k).age := by
  induction n generalizing k with
  | zero =>
    have same : k = i := by omega
    rwa [same,Nat.add_zero]
  | succ n ih =>
    rcases lt_trichotomy k i with before|same|after
    · have ready : k+1 < s.Q := by omega
      have prev := ih ready (by omega) (by omega)
      exact Stage.edge_next (Thirteen.swap _ _ _ (row.1.2 k ready)) prev
    · subst k
      unfold Stage.edgeAge at *
      omega
    have ready : k-1+1 = k := by omega
    have prev := ih (k:=k-1) (by omega) (by omega) (by omega)
    have next := Stage.edge_next (row.1.2 (k-1) (by omega)) prev
    rwa [ready] at next

theorem Restart.low (prev : Restart j o i u v) (gap : l+8*j.s.high=u)
    (safe : j.pitchGuard o l u)
    (near : |y-pitch j o i| ≤ 1000000*(j.s.B:ℤ))
    (range : h ∈ Set.Icc l (l+4*j.s.high)) (mem : belonging j.A o y h) :
    Phase.phase j y h ≤ 2000000 := by
  have pos := Damage.positive j.s
  have hu : h ≤ u := by
    have stop := range.2
    rify at stop pos gap ⊢;linarith only [stop,pos,gap]
  have paid : u ≤ h+8*j.s.high := gap.ge.trans (add_le_add_left range.1 _)
  have rows (p : Time) (date : p ∈ Set.Icc h u) : Nineteen.cohort j.r j.h o p := by
    apply prev.rows p date.2
    exact paid.trans (add_le_add date.1
      (mul_le_mul_of_nonneg_right (by norm_num) zero_le))
  have run : MemberRun j.A (pitch j o i) h u :=
    ⟨j.ground,hu,fun p date => ((rows p date).2 i prev.loss.site).2,
      fun p date => safe i prev.loss.site p ⟨range.1.trans date.1,date.2⟩⟩
  have drift := priorEight run paid
  have flag := prev.loss.mark.edge
  have low : Stage.edgeAge (s:=j.s) 19 (stateRow j.r j.h o h i).age := by
    change min (posAge j (pitch j o i) h) (j.s.U-posAge j (pitch j o i) h) ≤
      min (posAge j (pitch j o i) u) (j.s.U-posAge j (pitch j o i) u)+18 at drift
    change posAge j (pitch j o i) u ≤ 1 ∨ j.s.U ≤ posAge j (pitch j o i) u + 1 at flag
    change posAge j (pitch j o i) h ≤ 19 ∨ j.s.U ≤ posAge j (pitch j o i) h + 19
    omega
  obtain ⟨k,site,rfl⟩ := Cradle.Splice.spot mem
  have dif : |(k:ℤ)-i| ≤ 1000000 := by
    have B : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
    rw [show pitch j o k - pitch j o i = ((k:ℤ)-i)*j.s.B from by
      unfold pitch Nineteen.place;ring,abs_mul,abs_of_pos B] at near
    exact le_of_mul_le_mul_right near B
  rw [abs_le] at dif
  have small := onRow (s:=j.s) (n:=1000000) (rows h ⟨le_rfl,hu⟩).1
    prev.loss.site site low (by omega) (by omega)
  change posAge j (pitch j o k) h ≤ 19+1000000 ∨
    j.s.U ≤ posAge j (pitch j o k) h + (19+1000000) at small
  change min (posAge j (pitch j o k) h) (j.s.U-posAge j (pitch j o k) h) ≤ _
  omega

theorem Survey.next (f : Survey j e c X z x b q n)
    (prev : Restart j e.x i u v) (after : q+1 ≤ u)
    (launch : Launch j e.x (u+2*j.s.high) a) (done : a ≤ e.v) :
    4*Phase.phase j (pitch j e.x i) a+8000000000048 ≤ j.s.Q := by
  have pos := Damage.positive j.s
  have high : z+250000*j.s.high ≤ u :=
    (add_le_add_left (le_max_right _ _) _).trans (f.chosen.after.trans (le_self_add.trans after))
  have floor : 8*j.s.high ≤ u :=
    (mul_le_mul_of_nonneg_right (by norm_num : (8:Time) ≤ 250000) zero_le).trans
      (le_add_self.trans high)
  obtain ⟨l,date⟩ := exists_add_of_le floor
  rw [add_comm] at date
  have warm : z+40*j.s.high+10*j.s.high ≤ l := by
    rify at pos high date ⊢; linarith only [pos,high,date]
  have lu : l ≤ u := le_self_add.trans date.ge
  have ua : u ≤ a := le_self_add.trans (le_self_add.trans launch.start)
  have past : z+50*j.s.high ≤ l := by rwa [add_assoc,←add_mul,show (40:Time)+10=50 by norm_num] at warm
  have base : 2*j.s.high ≤ l :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 50) zero_le).trans (le_add_self.trans past)
  have span : a ≤ l+100000000000000*j.s.high := by
    have last := launch.stop
    rify at pos date last ⊢;linarith only [pos,date,last]
  have seen := f.route.area.paid past done base (span.trans (add_le_add_right (shortReach j) _))
  refine wideAt f.route.init seen prev.loss.site (lu.trans ua) span
    (Sprout.stamped (launch.first _ ⟨le_rfl,le_self_add⟩) prev.loss.site) ?_
  intro y near h range mem
  exact prev.low date.symm (Break.pitch_guard f.route.cluster.dry warm (ua.trans done)) near range mem

end
end Gacs.Paper.Frontier.Cradle.Glass.Debit
