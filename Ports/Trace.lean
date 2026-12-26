module

public import Debit22.Wide
public import Phase22.Corridor
public import Wait.Carry

/-! CLAUDE_1, 23 December 2026. §§17.2, 19.5. Phases traced back through a strike: `Phase.middle` and `Debit.Wide.middle`
for an arbitrary colony, on columns which lie away from the strike. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w : Time} {i k n : ℕ}

namespace Phase
/-- `middle` for any colony. -/
theorem back (i : ℕ)
    (read : Slice j o (pitch j o i) u v)
    (cols : ∀ y, ((∃ k, y = pitch j o k) ∧ |y-pitch j o i| ≤ 43*(j.s.B:ℤ)) → Seventeen.Locus.Column j.A y u v)
    (mem : belonging j.A o (pitch j o i) v) (ord : u ≤ v)
    (large : 1000000000000 < phase j (pitch j o i) v) :
    ∃ y, |y-pitch j o i| ≤ 43*(j.s.B:ℤ) ∧
      ∃ z ∈ Set.Icc u (u+4*j.s.high), belonging j.A o y z ∧
        phase j (pitch j o i) v ≤ phase j y z + 1000000000000 := by
  have funds := Sprout.funds j
  have law := j.protocol funds
  have paid : v ≤ u+reachSpan j.s := by
    refine read.span.trans (add_le_add_right ?_ _)
    unfold reachSpan
    apply mul_le_mul_of_nonneg_right _ zero_le
    exact_mod_cast (by have := Frontier.reach_modulus j.s; omega : 10000000000 ≤ 10000000*j.s.Q)
  have lag := paid.trans (add_le_add_right
    (le_self_add.trans (inside_full j.s) : reachSpan j.s ≤ attribSpan j.s) _)
  have slack := law.table.budget.safeAge
    (show budgetJ j.s ≤ splitYears + 2*lossJ j.s by unfold lossJ; omega)
  obtain ⟨k⟩ := Seventeen.Locus.trace law j.clearClock j.orders
    (P:={y | (∃ k, y = pitch j o k) ∧ |y-pitch j o i| ≤ 43*(j.s.B:ℤ)}) cols mem ord le_rfl (within_J lag) slack
  have nothing : k.paid = 0 := by
    by_contra! nz
    have bad := le_of_add_le_add_left (k.timePaid.trans read.span)
    have one : (1:Time) ≤ k.paid := by exact_mod_cast (show 1 ≤ k.paid by omega)
    exact (beforeRelease j.s).not_ge ((le_mul_of_one_le_left zero_le one).trans
      (bad.trans (mul_le_mul_of_nonneg_right (by norm_num) zero_le)))
  have len : k.length ≤ 43 := by
    have h := k.lengthPaid.trans (Nat.add_le_add_right (load_bound _ _) _)
    rwa [nothing,zero_mul,add_zero,show healSpan = 43 by decide] at h
  have d : |k.old.x-pitch j o i| ≤ 43*(j.s.B:ℤ) :=
    k.trace.reach.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast len) (by positivity))
  have bound := read.path k.trace le_rfl (by
    dsimp only;rw [sub_self,abs_zero,zero_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast len) (by positivity))
  change phase j (pitch j o i) v ≤ phase j k.old.x k.old.t + k.length*20000000002 at bound
  refine ⟨k.old.x,d,?_⟩
  rcases le_total k.old.t (u+4*j.s.high) with early|later
  · exact ⟨k.old.t,⟨k.dates.1,early⟩,k.mem,by omega⟩
  have root := (cols k.old.x ⟨onLine k.mem,d⟩).short k.dates.2
  have wait : u+j.s.high < u+4*j.s.high := by
    have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
    exact add_lt_add_right (lt_mul_of_one_lt_left pos (by norm_num)) _
  have along := initial_segment root (j.table funds) (k.stop ⟨onLine k.mem,d⟩) k.mem wait later
  have base (z : Time) (r : z ∈ Set.Icc (u+4*j.s.high) k.old.t)
      (kind : (atCell j.A ⟨k.old.x,z⟩).kind = .member) : belonging j.A o k.old.x z := by
    have live : heldFrom j.A o z k.old :=
      ⟨r.2,k.mem,fun p hit => along.2.2 p ⟨r.1.trans hit.1,hit.2⟩⟩
    exact (live.current root (j.table funds) (wait.trans_le r.1) le_rfl
      (read.seen _ (onLine k.mem) d _ k.dates)
      (read.seen _ (onLine k.mem) d _ ⟨le_self_add.trans r.1,r.2.trans k.dates.2⟩) kind).1
  have all (z : Time) (hz : z ∈ Set.Icc (u+4*j.s.high) k.old.t) : belonging j.A o k.old.x z := by
    apply base z hz
    by_contra off
    have cost := conversion read d (le_self_add.trans hz.1) k.dates.2 hz.2 k.mem off
      (fun v date => along.2.2 v ⟨hz.1.trans date.1,date.2⟩)
      (fun v date => base v ⟨hz.1.trans date.1,date.2⟩)
    omega
  have cost := read.price d le_self_add later k.dates.2 all
  exact ⟨_,⟨le_self_add,le_rfl⟩,all _ ⟨le_rfl,later⟩,by omega⟩

end Phase

namespace Debit.Wide
/-- `middle` for any colony. -/
theorem back (i : ℕ)
    (read : Slice j o (pitch j o i) u v)
    (cols : ∀ y, ((∃ k, y = pitch j o k) ∧ |y-pitch j o i| ≤ 1000000*(j.s.B:ℤ)) → Seventeen.Locus.Column j.A y u v)
    (mem : belonging j.A o (pitch j o i) v) (ord : u ≤ v)
    (large : 10000000000000000000000 < Phase.phase j (pitch j o i) v) :
    ∃ y, |y-pitch j o i| ≤ 1000000*(j.s.B:ℤ) ∧
      ∃ z ∈ Set.Icc u (u+4*j.s.high), belonging j.A o y z ∧
        Phase.phase j (pitch j o i) v ≤ Phase.phase j y z + 10000000000000000000000 := by
  have funds := Sprout.funds j
  have law := j.protocol funds
  have paid : v ≤ u+reachSpan j.s := by
    refine read.span.trans (add_le_add_right ?_ _)
    unfold reachSpan
    apply mul_le_mul_of_nonneg_right _ zero_le
    exact_mod_cast (by have := stockWidth j; omega : 100000000000000 ≤ 10000000*j.s.Q)
  have lag := paid.trans (add_le_add_right
    (le_self_add.trans (inside_full j.s) : reachSpan j.s ≤ attribSpan j.s) _)
  have slack := law.table.budget.safeAge
    (show budgetJ j.s ≤ splitYears + 2*lossJ j.s by unfold lossJ; omega)
  obtain ⟨k⟩ := Seventeen.Locus.trace law j.clearClock j.orders
    (P:={y | (∃ k, y = pitch j o k) ∧ |y-pitch j o i| ≤ 1000000*(j.s.B:ℤ)}) cols mem ord le_rfl (within_J lag) slack
  have budget : k.paid < 10000 := by
    by_contra! unjust
    have bad := le_of_add_le_add_left (k.timePaid.trans read.span)
    have one : (10000:Time) ≤ k.paid := by exact_mod_cast unjust
    have under := (mul_le_mul_of_nonneg_right one zero_le).trans bad
    have fee := beforeRelease j.s
    have pos := Damage.positive j.s
    rify at under fee pos
    linarith only [under,fee,pos]
  have len : k.length ≤ 1000000 := by
    have h := k.lengthPaid.trans (Nat.add_le_add_right (load_bound _ _) _)
    rw [show healSpan = 43 by decide] at h
    omega
  have d : |k.old.x-pitch j o i| ≤ 1000000*(j.s.B:ℤ) :=
    k.trace.reach.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast len) (by positivity))
  have bound := read.path k.trace le_rfl (by
    dsimp only;rw [sub_self,abs_zero,zero_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast len) (by positivity))
  change Phase.phase j (pitch j o i) v ≤ Phase.phase j k.old.x k.old.t + k.length*200000000000002 at bound
  refine ⟨k.old.x,d,?_⟩
  rcases le_total k.old.t (u+4*j.s.high) with early|later
  · exact ⟨k.old.t,⟨k.dates.1,early⟩,k.mem,by omega⟩
  have root := (cols k.old.x ⟨onLine k.mem,d⟩).short k.dates.2
  have wait : u+j.s.high < u+4*j.s.high := by
    have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
    exact add_lt_add_right (lt_mul_of_one_lt_left pos (by norm_num)) _
  have along := initial_segment root (j.table funds) (k.stop ⟨onLine k.mem,d⟩) k.mem wait later
  have base (z : Time) (r : z ∈ Set.Icc (u+4*j.s.high) k.old.t)
      (kind : (atCell j.A ⟨k.old.x,z⟩).kind = .member) : belonging j.A o k.old.x z := by
    have live : heldFrom j.A o z k.old :=
      ⟨r.2,k.mem,fun p hit => along.2.2 p ⟨r.1.trans hit.1,hit.2⟩⟩
    exact (live.current root (j.table funds) (wait.trans_le r.1) le_rfl
      (read.seen _ (onLine k.mem) d _ k.dates)
      (read.seen _ (onLine k.mem) d _ ⟨le_self_add.trans r.1,r.2.trans k.dates.2⟩) kind).1
  have all (z : Time) (hz : z ∈ Set.Icc (u+4*j.s.high) k.old.t) : belonging j.A o k.old.x z := by
    apply base z hz
    by_contra off
    have cost := conversion read d (le_self_add.trans hz.1) k.dates.2 hz.2 k.mem off
      (fun v date => along.2.2 v ⟨hz.1.trans date.1,date.2⟩)
      (fun v date => base v ⟨hz.1.trans date.1,date.2⟩)
    omega
  have cost := read.price d le_self_add later k.dates.2 all
  exact ⟨_,⟨le_self_add,le_rfl⟩,all _ ⟨le_rfl,later⟩,by omega⟩

end Debit.Wide

end
end Gacs.Paper.Frontier.Cradle.Glass
