module

public import Gacs.Paper.Frontier.ChargeDraw
public import Gacs.Paper.Frontier.ChargeInduct

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Banks.Patch
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Stage Stage.Ballot
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3900
set_option maxHeartbeats 1350000

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {lo hi t v q : Time}
    {i k pivot α β : ℕ} {r : Fin 3}
open Loading.Serving Pulse Pulse.BusRun
open scoped Control
variable {d e n u z l : ℕ}
open Parity.Height Cycle.Deposit

variable (b : Working j o lo hi pivot 2)
variable (on : i < j.s.Q)
include b on
theorem ear (l : lo < q) (h : v ≤ hi)
    (call : PhysicalRead j.A (point j o i) q v) :
    actBit (operand (sampleAt a j o i q)) (plane j o q i k) (Systematic.forward i) =
      hop a j o i q := by
  have obs := seenAt a j b on l h call
  rw [Systematic.forward,hop]
  split
  next zero =>
    subst i
    rw [actBit]
    change ((sampleAt a j o 0 q).center.old.retained &&
      (sampleAt a j o 0 q).center.head.addr == 0) = _
    rw [obs.addr,obs.old,Nat.cast_zero,BEq.rfl,Bool.and_true];rfl
  next nz =>
    rw [actBit]
    exact obs.localReads (some false,Systematic.relay) ⟨ours,fun _ => Nat.pos_of_ne_zero nz,
      show i-1 < j.s.Q by omega⟩

theorem hopWrite (l : lo < q) (h : v ≤ hi)
    (call : PhysicalRead j.A (point j o i) q v)
    (first : start j.s none ≤ heightAt j o i q) (last : heightAt j o i q < through j.s) :
    plane j o v i Systematic.relay = hop a j o i q := by
  have run := prepareAt a j b none on l h call first last
  rw [run _ ours rfl rfl]
  have eq : (prep j.s none (heightAt j o i q) i).action Systematic.relay =
      Systematic.forward i := by
    simp [prep,command,Syntax.prepareNarrow,Scope.number,Orders.act,
      show Systematic.relay ≠ Header.prepared by decide,Parity.written]
  rw [eq];exact ear a j b on l h call

theorem hopDone (l : lo < q) (h : v ≤ hi)
    (call : PhysicalRead j.A (point j o i) q v)
    (age : heightAt j o i q = through j.s) :
    plane j o v i Systematic.relay = plane j o q i Systematic.relay := by
  have z : 2*j.s.Q < Pulse.fee j.s := by
    have := (stages j.s).1;simp only [Pulse.fee,Visit.code];omega
  have first : start j.s none ≤ heightAt j o i q := by rw [age,through];omega
  have last : heightAt j o i q < start j.s none + Pulse.fee j.s := by rw [age,through];omega
  refine unchangedAt a j (commission a j b none i on _ _ l h call first last) ours ?_
  rw [age,accepts,Syntax.execute,through,Nat.add_sub_cancel_left]
  simp only [show (Header.atLevel j.s (slot none)).N = j.s.Q from rfl,
    ite_eq_right (Nat.lt_irrefl _),Syntax.stamp,Nat.sub_self,Nat.zero_mod,Nat.zero_ne_one,
    false_and,ite_false]
  exact ⟨rfl,rfl,rfl⟩

omit on in
theorem toPin (on : i < j.s.Q) (dt : t ∈ Set.Icc lo hi)
    (low : start j.s none + 2*i ≤ heightAt j o i t)
    (high : heightAt j o i t < through j.s) :
    hop a j o i t = draw a j o lo hi := by
  induction i generalizing t with
  | zero => rw [hop,ite_eq_left rfl];exact steadyAt a j b dt (by omega) high
  | succ i ih =>
    have prev : i < j.s.Q := by omega
    have r := (b.strip.rows t dt).2.1
    have left : heightAt j o i t ≤ heightAt j o (i+1) t + 1 :=
      pitch_distance (s:=j.s) (n:=1) r on i prev (by omega) (by omega)
    have right : heightAt j o (i+1) t ≤ heightAt j o i t + 1 :=
      pitch_distance (s:=j.s) (n:=1) r prev (i+1) on (by omega) (by omega)
    rw [hop,ite_eq_right (Nat.succ_ne_zero i),Nat.succ_sub_one]
    have first : openAt j.s 2 ≤ start j.s none := Nat.le_add_right _ _
    have small := b.small prev

    have size := (stages j.s).1
    let P := fun (d : ℕ) (m : Memory) =>
      start j.s none + 2*i < d → d ≤ through j.s →
        m.narrow Systematic.relay = draw a j o lo hi
    have result : P (heightAt j o i t) (Crossing.memory a j o i t) := by
      apply propagate b prev P le_rfl dt.1 dt.2
      · intro h;omega
      · intro k h x z;omega
      intro q v dq dv call day mono inc old target late
      have l : lo < q := by
        rcases dq.1.eq_or_lt with u|u
        · subst q;omega
        exact u
      rcases lt_or_eq_of_le (mono.trans late) with before|done
      · exact (hopWrite a j b prev l dv.2 call (by omega) before).trans
          (ih prev dq (by omega) before)
      exact (hopDone a j b prev l dv.2 call done).trans (old (by omega) done.le)
    exact result (by omega) (by omega)

end
end Gacs.Paper.Frontier.WorkBand.Banks.Patch
