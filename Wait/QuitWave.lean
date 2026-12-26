module

public import Gacs.Paper.Frontier.ChargeWave

/-! CLAUDE_1 (helper), 23 December 2026. §19.7. The command wave of one undamaged pass for the leave tag:
with bit 1 at the mouth and bit 0 next to it, every column has the leave tag at the end of the write. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Banks.Patch.Quit
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Stage Stage.Ballot
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3900
set_option maxHeartbeats 1350000

variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ} {o : ℤ} {lo hi t v q : Time}
    {i k pivot α β : ℕ} {r : Fin 3}
open Loading.Serving Pulse Pulse.BusRun
open scoped Control
variable {d e n l : ℕ} {u w : Time}
open Parity.Height Cycle.Deposit

open RoundCast Crossing
open Ballots (beginAge endAge hops nextPitch closer)
variable {B : Prop}

variable (b : Pass j o lo hi pivot r B) (z : Working j o lo hi pivot r)
    (mouth : Wave.mouth j.s+1 < j.s.Q)
    (low : ∀ u ∈ Set.Icc lo hi,
      beginAge j.s r ≤ heightAt j o (Wave.mouth j.s) u →
      heightAt j o (Wave.mouth j.s) u < beginAge j.s r + 4*j.s.Q + 2*Wave.mouth j.s →
      Caller.Field.terminal a.frame j.n (j.h (point j o (Wave.mouth j.s)) u) = true)
    (high : ∀ u ∈ Set.Icc lo hi,
      beginAge j.s r ≤ heightAt j o (Wave.mouth j.s+1) u →
      heightAt j o (Wave.mouth j.s+1) u < beginAge j.s r + 4*j.s.Q + 2*Wave.mouth j.s →
      Caller.Field.terminal a.frame j.n (j.h (point j o (Wave.mouth j.s+1)) u) = false)
include b z mouth low high

omit low in
theorem nextBit (date : t ∈ Set.Icc lo hi)
    (start : beginAge j.s r + 1 ≤ heightAt j o (Wave.mouth j.s+1) t)
    (cut : heightAt j o (Wave.mouth j.s+1) t < beginAge j.s r + 4*j.s.Q+2*Wave.mouth j.s) :
    bank r (memory a j o (Wave.mouth j.s+1) t).votes % 2 =
      0 := by
  let next := Wave.mouth j.s+1
  have on : next < j.s.Q := mouth
  have small : heightAt j o next lo + 7000 < beginAge j.s r := z.small on
  obtain ⟨u,low,mid,call,edge⟩ := b.passage.previous on date.1 date.2
    (by unfold next at *; omega)
  have op : beginAge j.s r ≤ heightAt j o next u := by unfold next at *; omega
  have date' : u ∈ Set.Icc lo hi := ⟨low,mid.trans date.2⟩
  have lift := z.heated on low date'.2 op
  have mono : heightAt j o next u ≤ heightAt j o next t :=
    z.strip.monotone on lift.le mid date.2
  have got := takeBit b on date' date call op
    (by unfold next at *; omega) (Nat.le_succ _) le_rfl
  dsimp only [next] at got
  rw [high u date' op (mono.trans_lt cut),Bool.toNat_false] at got
  omega

theorem mouthRead (prior : u ∈ Set.Icc lo hi)
    (date : t ∈ Set.Icc lo hi) (call : Gap15.producedAt j.A (point j o (Wave.mouth j.s)) u t)
    (start : beginAge j.s r + 2 ≤ heightAt j o (Wave.mouth j.s) u)
    (gather : heightAt j o (Wave.mouth j.s) u + 2 <
      beginAge j.s r + 4*j.s.Q+2*Wave.mouth j.s) :
    tag true (bank r (memory a j o (Wave.mouth j.s) t).votes) := by
  have next := mouth
  have on := Nat.lt_of_succ_lt next
  have first : heightAt j o (Wave.mouth j.s) u ≤ heightAt j o (Wave.mouth j.s+1) u + 1 :=
    pitch_distance (s:=j.s) (n:=1) (z.strip.rows u prior).2.1 next _ on (by omega) (by omega)
  have last : heightAt j o (Wave.mouth j.s+1) u ≤ heightAt j o (Wave.mouth j.s) u + 1 :=
    pitch_distance (s:=j.s) (n:=1) (z.strip.rows u prior).2.1 on _ next (by omega) (by omega)
  have hiBit := nextBit b z mouth high prior (by omega) (by omega)
  have got := takeBit b on prior date call (r:=r) (by omega) gather le_rfl (Nat.le_succ _)
  rw [adjacentBank b prior true on next (j.pitch_next o _).1] at got
  have k : 2 ∣ (2:ℕ)^(Store.wide j.s-1) := by
    have := WorkBand.Orders.width j.s
    exact pow_dvd_pow 2 (show 1 ≤ Store.wide j.s-1 by omega)
  have e := Nat.mod_mod_of_dvd (bank r (memory a j o (Wave.mouth j.s+1) u).votes) k
  have one : (Caller.Field.terminal a.frame j.n (j.h (point j o (Wave.mouth j.s)) u)).toNat = 1 := by
    rw [low u prior (by omega) (by omega)]; rfl
  unfold tag
  rw [ite_eq_left rfl]
  omega


/-- The timed wave need only reach the end of this Compute write.
The later off-wave updates will be checked on one column at a time. -/
theorem atWrite (i : ℕ) (on : i < j.s.Q) (t : Time) (date : t ∈ Set.Icc lo hi) :
    Crossing.ready j.s r i ≤ heightAt j o i t → heightAt j o i t ≤ beginAge j.s r + Pulse.fee j.s →
    right a j o i t true r := by
  have enter := mouth
  have mouth := Nat.lt_of_succ_lt enter
  generalize dist : hops i (Wave.mouth j.s) = d
  induction d using Nat.strong_induction_on generalizing i t with
  | ind d ih =>
    have paid := bounds z.room mouth on r
    have full := roomFor j.s r z.room
    have size := (stages j.s).1
    have small : heightAt j o i lo + 7000 < beginAge j.s r := z.small on
    have tight : beginAge j.s r + Pulse.fee j.s + 1 < Ballots.endAge j.s r := by
      have room := Banks.size j.s z.room
      have quad : 4*Eval.unit j.s ≤ Eval.span j.s := by unfold Eval.unit;omega
      unfold beginAge Ballots.endAge;omega
    have cost : 16*j.s.Q ≤ Pulse.fee j.s := by simp only [Pulse.fee,Visit.code];omega
    have cheap : beginAge j.s r < Crossing.ready j.s r i := by unfold Crossing.ready;split <;> omega
    apply propagate z on (fun k v => Crossing.ready j.s r i ≤ k → k ≤ beginAge j.s r + Pulse.fee j.s →
        tag true (bank r v.votes)) le_rfl date.1 date.2
    · intro h;omega
    · intro _ h _ f;change _ ≤ beginAge j.s r at h;omega
    intro q v day out call _ mono up prior late ends
    have final : beginAge j.s r + 14*j.s.Q ≤ heightAt j o i q + 2 →
        tag true (bank r (memory a j o i v).votes) := by
      intro stale
      have enough : Crossing.ready j.s r i ≤ heightAt j o i q := by
        unfold Crossing.ready hops; split <;> omega
      rw [tagEq (offWave b on day out call.called stale),ite_eq_right (by omega)]
      exact prior enough (mono.trans ends)
    by_cases pause : beginAge j.s r + 14*j.s.Q ≤ heightAt j o i q + 2
    · exact final pause
    have fresh := lt_of_not_ge pause
    by_cases head : i = Wave.mouth j.s
    · subst i
      have g : Crossing.ready j.s r (Wave.mouth j.s) = beginAge j.s r + 4 := by
        rw [Crossing.ready,ite_eq_left rfl]
      by_cases inner : heightAt j o (Wave.mouth j.s) q + 2 <
          beginAge j.s r + 4*j.s.Q + 2*Wave.mouth j.s
      · exact mouthRead b z enter low high day out call.called (by omega) inner
      rw [tagEq (nearer b on day out call.called (le_of_not_gt inner) fresh),ite_eq_left rfl]
      exact prior (by omega) (mono.trans ends)
    have step := closer head on mouth
    have now : Crossing.ready j.s r i = beginAge j.s r + 6*j.s.Q + 2*d := by
      rw [Crossing.ready,ite_eq_right head,dist]
    have mature : beginAge j.s r + 4*j.s.Q + 2*i ≤ heightAt j o i q + 2 := by omega
    rw [tagEq (nearer b on day out call.called mature fresh),ite_eq_right head,routed b day on mouth head]
    have lag : heightAt j o i q ≤ heightAt j o (nextPitch i (Wave.mouth j.s)) q + 1 :=
      pitch_distance (s:=j.s) (n:=1) (z.strip.rows q day).2.1 step.1 i on step.2.2.1 step.2.1
    apply ih (hops (nextPitch i (Wave.mouth j.s)) (Wave.mouth j.s)) (by omega)
      _ step.1 q day rfl
    · unfold Crossing.ready; split <;> omega
    · have reverse : heightAt j o (nextPitch i (Wave.mouth j.s)) q ≤ heightAt j o i q + 1 :=
        pitch_distance (s:=j.s) (n:=1) (z.strip.rows q day).2.1 on _ step.1 (by
          exact step.2.1) step.2.2.1
      omega



end
end Gacs.Paper.Frontier.WorkBand.Banks.Patch.Quit

#print axioms Gacs.Paper.Frontier.WorkBand.Banks.Patch.Quit.atWrite
