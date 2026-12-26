module

public import Gacs.Paper.Frontier.CrossingGather
public import Gacs.Paper.Uniform.LiveRoundChoice

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Crossing
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Stage Stage.Ballot
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3600
set_option maxHeartbeats 1200000

variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ} {o : ℤ} {lo hi u t w : Time}
    {i k pivot : ℕ} {r : Fin 3}


open RoundCast
open Ballots (beginAge endAge hops nextPitch closer)

def right (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    (j : Stage a.design δ) (o : ℤ) (i : ℕ) (t : Time) (wipe : Bool) (r : Fin 3) :=
  tag wipe (bank r (memory a j o i t).votes)

variable {z : Ten.Input j.U.S}
  (b : Stretch j o lo hi pivot) (data : Feeds j o lo hi r z)
  (scope : z.center.2.1.kind = .vac ∨ (issued a j z).kind ≠ .vac)

def safe (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    (j : Stage a.design δ) (o : ℤ) (lo hi : Time) (wipe : Bool) (r : Fin 3) :=
  ∀ i < j.s.Q, ∀ t ∈ Set.Icc lo hi, ready j.s r i ≤ heightAt j o i t →
    right a j o i t wipe r

include b data scope
/-- Induct first in distance to the two taps, then through the actual calls
at that distance. A closing write in the third register is discharged below
using the first two registers, not a fourth round of service. -/
theorem wave (repair : r = 2 → ∀ i < j.s.Q, ∀ t ∈ Set.Icc lo hi,
    heightAt j o i t + 1 = j.s.process →
    right a j o i t (decide (z.center.2.1.kind = .vac)) r →
    tag (decide (z.center.2.1.kind = .vac)) (choose (memory a j o i t).votes)) :
    safe a j o lo hi (decide (z.center.2.1.kind = .vac)) r := by
  intro i on t date
  have mouth := Nat.lt_of_succ_lt (WorkBand.Orders.door (j:=j) (sized a) z)
  generalize dist : hops i (Wave.mouth j.s) = d
  induction d using Nat.strong_induction_on generalizing i t with
  | ind d ih =>
    have paid := bounds b.room mouth on r
    have full := roomFor j.s r b.room
    have size := (stages j.s).1
    have small := b.small on
    have cheap := compute j.s b.room
    apply advance b on (fun k v => ready j.s r i ≤ k →
        tag (decide (z.center.2.1.kind = .vac)) (bank r v.votes)) le_rfl date.1 date.2
    · intro h;omega
    · intro _ _ _ h;omega
    intro q v day out call _ _ up prior late
    have final : beginAge j.s r + 14*j.s.Q ≤ heightAt j o i q + 2 →
        tag (decide (z.center.2.1.kind = .vac)) (bank r (memory a j o i v).votes) := by
      intro stale
      have enough : ready j.s r i ≤ heightAt j o i q := by
        unfold ready hops; split <;> omega
      rw [tagEq (after b on day out call.called stale)]
      split
      next closed => exact repair closed.1 i on q day closed.2 (prior enough)
      · exact prior enough
    by_cases pause : beginAge j.s r + 14*j.s.Q ≤ heightAt j o i q + 2
    · exact final pause
    have fresh := lt_of_not_ge pause
    by_cases head : i = Wave.mouth j.s
    · subst i
      have g : ready j.s r (Wave.mouth j.s) = beginAge j.s r + 4 := by
        rw [ready,ite_eq_left rfl]
      by_cases inner : heightAt j o (Wave.mouth j.s) q + 2 <
          beginAge j.s r + 4*j.s.Q + 2*Wave.mouth j.s
      · exact mouthBit b data scope day out call.called (by omega) inner
      rw [tagEq (relay b on day out call.called (le_of_not_gt inner) fresh),ite_eq_left rfl]
      exact prior (by omega)
    have step := closer head on mouth
    have now : ready j.s r i = beginAge j.s r + 6*j.s.Q + 2*d := by
      rw [ready,ite_eq_right head,dist]
    have mature : beginAge j.s r + 4*j.s.Q + 2*i ≤ heightAt j o i q + 2 := by omega
    rw [tagEq (relay b on day out call.called mature fresh),ite_eq_right head,toward b day on mouth head]
    have lag : heightAt j o i q ≤ heightAt j o (nextPitch i (Wave.mouth j.s)) q + 1 :=
      pitch_distance (s:=j.s) (n:=1) (b.strip.rows q day).2.1 step.1 i on step.2.2.1 step.2.1
    apply ih (hops (nextPitch i (Wave.mouth j.s)) (Wave.mouth j.s)) (by omega)
      _ step.1 q day rfl
    unfold ready; split <;> omega

omit b data scope in
theorem voteTwo {v : Votes} {wipe : Bool}
    (h : tag wipe v.joined ∧ tag wipe v.broadcast ∨
      tag wipe v.joined ∧ tag wipe v.order ∨ tag wipe v.broadcast ∧ tag wipe v.order) :
    tag wipe (choose v) := by
  have rule := decided v.joined v.broadcast v.order
  cases wipe
  · exact rule.2.2 h
  · exact rule.2.1 1 h

end
end Gacs.Paper.Frontier.WorkBand.Crossing
