module

public import Span22.Pin

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Long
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

/-- The reset and rate inputs, discharged for the real strip in Span22.Depart. -/
structure Toll (j : MachineStage g) (o x : ℤ) (l u : Time) : Prop where
  zero : ∀ {d r}, PhysicalRead j.A x d r → member j.A x d → member j.A x r →
      (j.data x d).core.val.age.val = 0 → (j.data x r).core.val.doomed = false
  rate : ∀ r ∈ Set.Icc l u, belonging j.A o x r → j.s.Q ≤ 4*Phase.phase j x r →
      Pace.LocalRate j o x r u

def cost (s : Level) := 1000000000000000*s.Q

theorem room (j : MachineStage g) : 1000000*(2*cost j.s+3)+2*j.s.Q < j.s.U := by
  have hi : 10^25 ≤ j.s.plan.R :=
    (by decide : 10^25 ≤ Lift21.wideEnough).trans (Assembly.receiver.room g)
  have q0 := stockWidth j
  have p : 0 < j.s.next.P := (Eleven.lengths j.s.plan (j.s.n+1)).2.2.1
  have l : 10^25 ≤ j.s.plan.R*j.s.next.P := hi.trans (Nat.le_mul_of_pos_right _ p)
  have h := Nat.mul_le_mul_right j.s.Q l
  unfold cost Level.U Level.stop Level.growing Level.process
  omega

structure Held (j : MachineStage g) (o x : ℤ) (v : Time) (k : ℕ) : Prop where
  home : belonging j.A o x v
  edge : j.s.U ≤ (j.data x v).core.val.age.val+1000000*k+1
  sealedAt : (j.data x v).core.val.doomed = true ∨
    4*(j.data x v).core.val.age.val+j.s.Q ≤ 4*j.s.U

theorem Held.change (m : Held j o x v k) (eq : j.h x a = j.h x v) :
    Held j o x a k := by
  have same : j.data x a = j.data x v := congrArg (fun h => (j.cell h).2) eq
  have origin : Twelve.origin x (j.data x v).core.val.toHead = o := m.home.1
  have state : (j.data x v).kind = .member := m.home.2
  refine ⟨⟨?_,?_⟩,by rw [same]; exact m.edge,by rw [same];exact m.sealedAt⟩
  · change Twelve.origin x (j.data x a).core.val.toHead = o
    rwa [same]
  · change (j.data x a).kind = .member
    rwa [same]

theorem Held.pull (m : Held j o x v k) (bill : Toll j o x l u)
    (when : v ∈ Set.Icc l u) (cap : k ≤ 2*cost j.s+2) (read : PhysicalRead j.A x a v) :
    Held j o x a (k+1) := by
  have r := room j
  have edge := m.edge
  by_cases cold : 4*j.s.U < 4*(j.data x v).core.val.age.val+j.s.Q
  · have flag := m.sealedAt.resolve_right cold.not_ge
    have high : j.s.U-2*j.s.Q < (j.data x v).core.val.age.val := by omega
    obtain ⟨mem,same,prev,age⟩ := Shut.actual read m.home.2 flag high
    have home : belonging j.A o x a := by
      refine ⟨?_,mem⟩
      change x - (j.data x a).core.val.addr.val*j.s.B = o
      rw [same]
      exact m.home.1
    rcases age with up|rev
    · exact ⟨home,by omega,.inl prev⟩
    exact (Bool.false_ne_true ((bill.zero read mem m.home.2 rev.1).symm.trans flag)).elim
  have hot : j.s.Q ≤ 4*Phase.phase j x v := by
    change j.s.Q ≤ 4 * min (j.data x v).core.val.age.val (j.s.U - (j.data x v).core.val.age.val)
    omega
  have short : v ≤ a+Pace.block j := read.short.le.trans
    (add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 131000000)) _)
  obtain ⟨home,_,earlier,later⟩ := bill.rate _ when m.home hot a v read.before.le when.2
    short le_self_add short
  change (j.data x a).core.val.age.val ≤ (j.data x v).core.val.age.val at earlier
  change (j.data x v).core.val.age.val ≤ (j.data x a).core.val.age.val+1000000 at later
  exact ⟨home,by omega,.inr (by omega)⟩

theorem retreat (m : Held j o x u 0) (bill : Toll j o x l u)
    (short : u ≤ l+(cost j.s:Time)*j.s.high)
    (run : MemberRun j.A x a u) (low : l ≤ a) :
    ∃ k, k ≤ 2*cost j.s+2 ∧ Held j o x a k := by
  obtain ⟨grid⟩ := PairGrid.build j.ground.regular.finite x x run.first
  have cap := j.grid_span run grid (short.trans (add_le_add_left low _))
  have reverse (i : ℕ) (time : i ≤ grid.n) (k : ℕ) (lim : k+i ≤ grid.n)
      (seen : Held j o x (grid.date i) k) : Held j o x (grid.date 0) (k+i) := by
    induction i generalizing k with
    | zero => exact seen
    | succ i ih =>
      rw [show k+i.succ = k+1+i by omega]
      refine ih (Nat.le_of_succ_le time) (k+1) (by omega) ?_
      by_cases same : j.A.h x (grid.date (i+1)) = j.A.h x (grid.date i)
      · have old := seen.change same.symm
        have cost' := old.edge
        exact ⟨old.home, by omega, old.sealedAt⟩
      obtain ⟨z,read,equal⟩ := PairGrid.active (A:=j.A) grid run time same
      have dates := grid.point time
      exact (seen.pull bill ⟨low.trans dates.1,dates.2.1⟩ (by omega) read).change equal.symm
  refine ⟨0+grid.n,by omega,?_⟩
  have result := reverse grid.n le_rfl 0 (by omega) (by rw [grid.last];exact m)
  rwa [grid.first] at result

theorem prior (loss : Debit.Loss j o i u v) (init : j.startBirth)
    (bill : Toll j o (pitch j o i) l u) (short : u ≤ l+(cost j.s:Time)*j.s.high)
    (span : l ≤ u)
    (safe : ∀ r ∈ Set.Icc l u, Fourteen.guard j.M j.h (pitch j o i) r true) :
    belonging j.A o (pitch j o i) l := by
  let x := pitch j o i
  have mark := Recall.from_loss loss
  have m : Held j o x u 0 := ⟨mark.home,by simpa using mark.edge,.inl mark.flag⟩
  by_cases full : ∀ v ∈ Set.Icc l u, Seventeen.member j.A x v
  · obtain ⟨_,_,held⟩ := retreat m bill short ⟨j.ground,span,full,safe⟩ le_rfl
    exact held.home
  push Not at full
  obtain ⟨c,⟨lc,soon⟩,off⟩ := full
  have old := m.home
  have tick (q : Time) : atCell j.A ⟨x,q⟩ = atCell j.A ⟨x,⌊q⌋₊⟩ :=
    congrArg (fun m => (j.cell m).2.core.val) (j.gridline x q)
  let P (k : ℕ) := (atCell j.A ⟨x,(k:Time)⟩).kind ≠ .member
  have bad : P ⌊c⌋₊ := by unfold P;rw [←tick c];exact off
  let k := Nat.findGreatest P ⌊u⌋₊
  have found : P k := Nat.findGreatest_spec (P:=P) (Nat.floor_mono soon) bad
  have index : ⌊c⌋₊ ≤ k := Nat.le_findGreatest (Nat.floor_mono soon) bad
  have prev : k < ⌊u⌋₊ := by
    refine lt_of_le_of_ne (Nat.findGreatest_le (P:=P) _) ?_
    intro eq
    apply found
    rw [eq,← tick u]
    exact old.2
  have paid : (k:Time)+1 ≤ u := by
    simpa using (Nat.cast_le (α:=Time) |>.mpr (Nat.succ_le_of_lt prev)).trans (Nat.floor_le zero_le)
  have begun : c < (k:Time)+1 := (Nat.lt_floor_add_one c).trans_le
    (add_le_add_left (Nat.cast_le.mpr index) _)
  have last (z : Time) (hz : z ∈ Set.Icc ((k:Time)+1) u) : Seventeen.member j.A x z := by
    by_contra notMem
    have f : P ⌊z⌋₊ := by unfold P;rw [←tick z];exact notMem
    have newer : k+1 ≤ ⌊z⌋₊ := Nat.le_floor (by simpa using hz.1)
    exact (not_le_of_gt (Nat.lt_succ_self _)) (newer.trans (Nat.le_findGreatest (Nat.floor_mono hz.2) f))
  have now := lc.trans_lt begun
  have run : MemberRun j.A x ((k:Time)+1) u :=
    ⟨j.ground,paid,last,fun z date => safe z ⟨now.le.trans date.1,date.2⟩⟩
  obtain ⟨n,cap,flag⟩ := retreat m bill short run now.le
  obtain ⟨w,read,eq⟩ := Debit.first_read init (safe _ ⟨now.le,paid⟩) found flag.home.2
  have prev := flag.pull bill ⟨now.le,paid⟩ cap read
  exact (found (prev.change eq.symm).home.2).elim

end
end Gacs.Paper.Frontier.Cradle.Glass.Long
