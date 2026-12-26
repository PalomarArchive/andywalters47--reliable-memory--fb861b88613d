module

public import Ports.Span

/-! CLAUDE_1, 24 December 2026. §§8.6, 17-19. **A sample away from the strike.** Its row is whole and even, each of its cells runs through the ages of
the slot by its own calls, and its dates leave room for the light and for the mail. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
open Cradle.Glass
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val}
variable {e : j.Task} {q : Six.Schedule (completed e).window} {b i k m n r : ℕ} {s t : Time} {P T : ℕ → Time} {L H : ℕ → ℕ → Time}

/-- What a sample away from the strike offers. -/
structure Fair (e : j.Task) (q : Six.Schedule (completed e).window) (n : ℕ) (L H : Time) : Prop where
  lo : Gate (completed e).window q.pivot q.summit (n-4*j.s.Q) L
  hi : Gate (completed e).window q.pivot q.summit (n+4100*j.s.Q) H
  size : FiveEcho.spacing j.s ≤ n ∧ n+FiveEcho.spacing j.s ≤ j.s.compute
  warm : (completed e).window.u+3000*j.s.high ≤ L
  dry : ¬risk (completed e).window (L-3000*j.s.high) H

theorem roomR (j : Stage (Assembly.receiver.design g) g.val) : 400000000 ≤ j.s.plan.R := le_trans (by decide) (Assembly.receiver.room g)

theorem risk_mono {f : j.RecoveryWindow} {a a' c c' : Time} (h : risk f a c) (l : a' ≤ a) (u : c ≤ c') : risk f a' c' := by
  obtain ⟨w,hit,x,y⟩ := h
  exact ⟨w,hit,x.trans (add_le_add_left u _),l.trans y⟩

namespace Fair
variable {L H : Time} (f : Fair e q n L H)
include f

theorem order : L < H := f.lo.ordered f.hi (by have := f.size; have := (slot_sizes j).2.1; omega)

theorem base : (completed e).window.u ≤ L-3000*j.s.high ∧ L-3000*j.s.high+3000*j.s.high = L :=
  ⟨le_tsub_of_add_le_right f.warm,tsub_add_cancel_of_le (le_add_self.trans f.warm)⟩

theorem calm (ht : t ≤ H) : j.RimStrip e.x (L-3000*j.s.high) t q.pivot ∧ ∀ u ∈ Set.Icc (L-3000*j.s.high) t, members j.r j.h e.x u :=
  q.above.calm (roomR j) f.base.1 (ht.trans f.hi.hi.le) (fun bad => f.dry (risk_mono bad le_rfl ht))

theorem row (ht : t ∈ Set.Icc L H) : members j.r j.h e.x t := (f.calm ht.2).2 t ⟨tsub_le_self.trans ht.1,le_rfl⟩

theorem even (ht : t ∈ Set.Icc L H) (on : i < j.s.Q) :
    heightAt j e.x i t ≤ heightAt j e.x q.pivot t+j.s.Q ∧ heightAt j e.x q.pivot t ≤ heightAt j e.x i t+j.s.Q := by
  have row := f.row ht
  have ip : q.pivot < j.s.Q := Nat.lt_of_succ_lt q.above.core.inner.2
  exact ⟨pitch_distance (n:=j.s.Q) row.2.1 ip _ on (by omega) (by omega),pitch_distance (n:=j.s.Q) row.2.1 on _ ip (by omega) (by omega)⟩

theorem strand (on : i < j.s.Q) : Verdict.Strand (Set.Icc L H) (heightAt j e.x i) (fun t => Post.memory j e.x i t)
    (fun u v => PhysicalRead j.A (point j e.x i) u v) :=
  strand_strip (e:=(completed e).window) (M:=fun x => Caller.bank (Ribbon.receiver305 g).frame j.n x) (I:=Set.Icc L H) (m:=L) on f.base.2.le
    (fun _ ht => ht.1) (fun _ ht _ ls st => ⟨ls,st.trans ht.2⟩) (fun _ ht => (f.calm ht.2).1) (fun _ _ h _ _ => h)

/-- The pivot is slow: `r` ages take at least `80 r` upper dwells. -/
theorem pace (hs : s ∈ Set.Icc L H) (ht : t ∈ Set.Icc L H) (st : s ≤ t) (big : j.s.Q ≤ r)
    (up : heightAt j e.x q.pivot s+r ≤ heightAt j e.x q.pivot t) : s+((80*r : ℕ):Time)*j.s.high ≤ t := by
  have us : (completed e).window.u ≤ s := (le_self_add.trans f.warm).trans hs.1
  obtain ⟨K,x,y⟩ := q.above.dry (roomR j) us st (ht.2.trans f.hi.hi.le) (fun bad => f.dry (risk_mono bad (tsub_le_self.trans hs.1) ht.2))
  change 132*heightAt j e.x q.pivot t ≤ 132*heightAt j e.x q.pivot s+745144+K at x
  have Q := (slot_sizes j).2.1
  have k : 131*r ≤ K := by omega
  have k' : (131*r : ℝ) ≤ K := by exact_mod_cast k
  have ratio : 2*j.s.high ≤ 3*j.s.low := (limits j.s).2.2.2.2
  rify at y ratio ⊢
  have p := NNReal.coe_nonneg j.s.low
  have p' := NNReal.coe_nonneg j.s.high
  have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg _
  have m1 := mul_le_mul_of_nonneg_right k' p
  have m2 := mul_le_mul_of_nonneg_left ratio r0
  have m3 := mul_nonneg r0 p'
  nlinarith only [y,m1,m2,m3]

theorem mono (hs : s ∈ Set.Icc L H) (ht : t ∈ Set.Icc L H) (up : heightAt j e.x q.pivot s < heightAt j e.x q.pivot t) : s ≤ t := by
  by_contra! h
  exact ((f.strand (Nat.lt_of_succ_lt q.above.core.inner.2)).mono t ht s hs h.le).not_gt up

/-- **An open cell at the end of the sample was open all along.** -/
theorem open_back (R : Rule j) (on : i < j.s.Q) (op : listens e i H) (ht : t ∈ Set.Icc L H) (up : n < heightAt j e.x i t) : listens e i t := by
  by_contra shut
  have shut : (Post.memory j e.x i t).latch.receiving = false := Bool.eq_false_of_not_eq_true shut
  have top : H ∈ Set.Icc L H := ⟨f.order.le,le_rfl⟩
  have pos : 0 < j.s.high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  refine Bool.false_ne_true (((f.strand on).induct (fun k x => n < k ∧ x.latch.receiving = false) t H ht top ht.2 ⟨up,shut⟩ ?_).2.symm.trans op)
  intro u v _ hv call le _ ⟨l,ih⟩
  have a0 := f.base.2
  have lu : L-3000*j.s.high ≤ u := by
    have x := call.short
    change v < u+j.s.high at x
    have y := hv.1
    rify at x y a0 pos ⊢; linarith only [x,y,a0,pos]
  have mu := (f.calm hv.2).2 u ⟨lu,call.before.le⟩
  have hiage := (f.strand on).mono v hv H top hv.2
  have eH := (f.even top on).1
  have aH := f.hi.age
  change heightAt j e.x q.pivot H = _ at aH
  have sz := f.size
  obtain ⟨sp,Q,bl,_,_,_⟩ := slot_sizes j
  obtain ⟨view,tap,old,_,step⟩ := R (point j e.x i) u (mu.2.2 i on).2 (show heightAt j e.x i u < _ by omega)
  obtain ⟨raw,new⟩ := step v call ((f.row hv).2.2 i on).2
  refine ⟨l.trans_le le,?_⟩
  change (Caller.bank (Ribbon.receiver305 g).frame j.n (j.h (point j e.x i) v)).latch.receiving = false
  rw [new]
  exact FiveEcho.select_shut view tap raw (show _ ≤ heightAt j e.x i u by omega) (by rw [old]; exact ih)

theorem cell (R : Rule j) (slot : ∃ q, 0 < q ∧ q ≤ 512 ∧ n = q*FiveEcho.spacing j.s) (on : i < j.s.Q) (op : listens e i H) :
    OneCell j (point j e.x i) n L H (fun u v => PhysicalRead j.A (point j e.x i) u v) := by
  obtain ⟨sp,Q,bl,_,_,_⟩ := slot_sizes j
  have sz := f.size
  have bot := (f.even ⟨le_rfl,f.order.le⟩ on).1
  have top := f.even ⟨f.order.le,le_rfl⟩ on
  have a0 : heightAt j e.x q.pivot L = _ := f.lo.age
  have a1 : heightAt j e.x q.pivot H = _ := f.hi.age
  exact ⟨slot,by omega,sz.2,f.order.le,show heightAt j e.x i L ≤ n by omega,⟨show _ ≤ heightAt j e.x i H by omega,show heightAt j e.x i H < _ by omega⟩,
    f.strand on,fun _ _ h => h,fun t ht => ((f.row ht).2.2 i on).2,fun t ht up => f.open_back R on op ht up⟩

end Fair
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
