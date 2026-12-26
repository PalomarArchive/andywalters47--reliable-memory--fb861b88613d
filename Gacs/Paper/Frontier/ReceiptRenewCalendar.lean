module

public import Gacs.Paper.Frontier.ReceiptRenewSeed
public import Gacs.Paper.Frontier.ReceiptReserveMouthQuiet

/-! §19.4. A fresh intervening Finish discharges both initial latch hypotheses. Choose a physical cut after the given common age deadline, on a single reference address. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section
variable {both : Bool}

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot

open Live.Desk Loading Caller
namespace Reopen
open scoped Control
variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
  {x o : ℤ} {u w t lo hi b : Time} {i k : ℕ}
local notation "Bank" => Caller.bank a.frame j.n

open Reserve.Mouth
theorem agenda (b : ReceiverSpan j o lo hi k both) (fee : 1024 ≤ j.s.plan.K)
    (n : ℕ) (paid : Live.margin j.s ≤ n)
    (before : n + 4*j.s.Q ≤ j.s.compute) :
    ∃ cut, Agenda j o lo hi n cut ∧
      ∀ i, i < j.s.Q → heightAt j o i cut ≤ n+3*j.s.Q+1 := by
  have floor := (stages j.s).1
  have zero : 0 < j.s.Q := by omega
  have price : 1024*j.s.Q ≤ n := (Nat.mul_le_mul_right _ fee).trans paid
  obtain ⟨u,v,call,_,post⟩ := Post.timed a j b zero
    (show heightAt j o 0 lo < n+2*j.s.Q by have := b.small zero; have m := b.modest zero; change _ ≤ Live.margin j.s+_ at m;omega) (by omega)
  have first : lo ≤ v := call.start.trans call.before.le
  have warm : EarlyStrip.margin j lo ≤ v := by
    by_contra! bad
    have length : v ≤ lo+(↑(2820:ℕ):Time)*j.s.high := by
      rw [Nat.cast_ofNat]; exact bad.le
    have := b.drift zero le_rfl first call.endAt length
    have := b.small zero; have m := b.modest zero; change _ ≤ Live.margin j.s+_ at m
    omega
  have range (m : ℕ) (on : m < j.s.Q) :
      n+1 < heightAt j o m v ∧ heightAt j o m v ≤ n+3*j.s.Q+1 := by
    have p := (b.strip.rows v ⟨first,call.endAt⟩).2.1
    have s := pitch_distance (s:=j.s) (n:=j.s.Q) p on 0 zero (by omega) (by omega)
    have t := pitch_distance (s:=j.s) (n:=j.s.Q) p zero m on (by omega) (by omega)
    change (stateRow j.r j.h o v 0).age.val = _ at post
    change _ < (stateRow j.r j.h o v m).age.val ∧ (stateRow j.r j.h o v m).age.val ≤ _
    omega
  refine ⟨v,⟨fee,paid,warm,call.endAt,?_⟩,
    fun m ok => (range m ok).2⟩
  intro m ok
  exact ⟨(range m ok).1,by have := (range m ok).2;omega⟩

theorem deadline (b : Stretch j o lo hi k) (fee : 1024 ≤ j.s.plan.K)
    (seed : PreparedAt a j o lo) (n : ℕ) (paid : Live.margin j.s ≤ n)
    (before : n + 4*j.s.Q ≤ j.s.compute) :
    ∃ cut, Calendar j o lo hi n cut ∧
      ∀ i, i < j.s.Q → heightAt j o i cut ≤ n+3*j.s.Q+1 := by
  obtain ⟨v,witness,sizes⟩ := agenda a j b fee n paid before
  exact ⟨v,⟨witness.large,witness.margin,witness.warm,witness.last,witness.inside,
    fun m ok => (seed m ok).1⟩,sizes⟩

theorem quiet {d : Bool} (fee : 1024 ≤ j.s.plan.K) (seed : PreparedAt a j o lo)
    (silent : ∀ i < j.s.Q, ∀ ⦃w u p⦄, Post.Read j o lo hi i w u p → p ≤ t →
      (Post.offer j.s (Post.port j o i u) d).age.isSome = true →
        heightAt j o i u + Live.quiet j.s ≤ Live.margin j.s) :
    Reserve.Mouth.Quiet j o lo hi t d := by
  intro m h
  have q : 1024*j.s.Q ≤ Live.margin j.s := Nat.mul_le_mul_right _ fee
  refine ⟨?_,silent m h⟩
  have := (seed m h).2 d
  unfold Live.quiet
  omega

end Reopen

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
