module

public import Gacs.Paper.Frontier.CrossingBus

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

variable {s : Level}

def ready (s : Level) (r : Fin 3) (i : ℕ) :=
  if i = Wave.mouth s then beginAge s r + 4
  else beginAge s r + 6*s.Q + 2*hops i (Wave.mouth s)

theorem roomFor (s : Level) (r : Fin 3) (room : 400000000 ≤ s.plan.R) :
    beginAge s r + 16*s.Q < endAge s r := by
  have := (interval s r room).2.2.2
  have := (stages s).1
  have : 4*Eval.unit s ≤ Eval.span s := by unfold Eval.unit; omega
  unfold beginAge endAge; omega

theorem bounds (room : 400000000 ≤ s.plan.R) (mouth : Wave.mouth s < s.Q)
    (on : i < s.Q) (r : Fin 3) :
    s.compute < ready s r i ∧ ready s r i + 1 < endAge s r ∧ endAge s r ≤ s.process := by
  have := roomFor s r room
  have := (stages s).1
  have := Ballots.spanSize s r room
  unfold ready hops
  split <;> omega

theorem tickIn (first : beginAge s r ≤ k) (last : k < endAge s r) :
    (Live.clock s k).tick = k - Wave.origin s r := by
  have low : Wave.origin s r ≤ k := by unfold beginAge at first; omega
  have cut : k - Wave.origin s r < Eval.span s := by unfold endAge at last; omega
  have q : k - s.compute = k - Wave.origin s r + Eval.span s*r.val := by
    rw [Nat.mul_comm]; unfold Wave.origin at low ⊢; omega
  change (k - s.compute) % Eval.span s = _
  rw [q, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt cut]

theorem placed (openAt : beginAge s r ≤ k) (shut : k < endAge s r)
    (i : ℕ) :
    (Live.clock s k).tick < RoundCast.place s.Q (Live.clock s k) i ↔
    k + 2 < beginAge s r + 4*s.Q + 2*i := by
  rw [tickIn openAt shut,RoundCast.place, Int.toNat_natCast]
  change _ < 3*Eval.unit s + 4*s.Q + 2*i ↔ _
  unfold beginAge at openAt ⊢
  omega

theorem echoes (openAt : beginAge s r ≤ k) (shut : k < endAge s r) :
    (Live.clock s k).tick < done s.Q (Live.clock s k) ↔
    k + 2 < beginAge s r + 14*s.Q := by
  rw [tickIn openAt shut,done]
  change _ < 3*Eval.unit s + 14*s.Q ↔ _
  unfold beginAge at openAt ⊢
  omega

variable (b : Stretch j o lo hi pivot)
include b

/-- Gathering only needs the low bit of the next cell's bank. -/
theorem gathering (on : i < j.s.Q) (day : u ∈ Set.Icc lo hi)
    (out : t ∈ Set.Icc lo hi) (call : Gap15.producedAt j.A (point j o i) u t)
    (start : beginAge j.s r ≤ heightAt j o i u)
    (early : heightAt j o i u + 2 < beginAge j.s r + 4*j.s.Q + 2*i)
    (d : Wave.mouth j.s ≤ i) (small : i ≤ Wave.mouth j.s + 1) :
    bank r (memory a j o i t).votes % 4 =
      ((Caller.Field.terminal a.frame j.n (j.h (point j o i) u)).toNat +
      2 * (bank r ((port a j o i u).side true).old % 2^(Store.wide j.s - 1))) % 4 := by
  have := roomFor j.s r b.room
  have limit := (Ballots.spanSize j.s r b.room).2.2
  have endTime : heightAt j o i u < endAge j.s r := by omega
  have notClose : ¬(r = 2 ∧ heightAt j o i u + 1 = j.s.process) := by omega
  have capture := (Ballots.active _ r b.room _).2 ⟨start,endTime⟩
  have lim : i < Wave.mouth j.s + Store.wide j.s := by
    have := WorkBand.Orders.width j.s;omega
  have incl : (Wave.mouth j.s:ℤ) ≤ i ∧ (i:ℤ) < (Wave.mouth j.s + Store.wide j.s : ℕ) :=
    ⟨by omega,by omega⟩
  rw [bankStep b on day out call r,ite_eq_right notClose]
  unfold RoundCast.cast
  simp only [input b on day call,capture,ite_true,ite_eq_left ((placed start endTime i).2 early),
    show payloadStart j.s (utility j.s.next) = Wave.mouth j.s from rfl]
  have inner : (Wave.mouth j.s:ℤ) ≤ i ∧ (i:ℤ) <
      (Wave.mouth j.s + (Live.simulated j.s (utility j.s.next)).orderBits : ℕ) := incl
  rw [ite_eq_left inner]
  rfl

theorem relay (on : i < j.s.Q) (day : u ∈ Set.Icc lo hi)
    (out : t ∈ Set.Icc lo hi) (call : Gap15.producedAt j.A (point j o i) u t)
    (priorEnd : beginAge j.s r + 4*j.s.Q + 2*i ≤ heightAt j o i u + 2)
    (fresh : heightAt j o i u + 2 < beginAge j.s r + 14*j.s.Q) :
    bank r (memory a j o i t).votes % 4 =
      (if i = Wave.mouth j.s then bank r (memory a j o i u).votes
       else bank r ((port a j o i u).side (decide ((i:ℤ) < (Wave.mouth j.s:ℤ)))).old) % 4 := by
  have := roomFor j.s r b.room
  have := (stages j.s).1
  have limit := (Ballots.spanSize j.s r b.room).2.2
  have endTime : heightAt j o i u < endAge j.s r := by omega
  have start : beginAge j.s r ≤ heightAt j o i u := by omega
  have notClose : ¬(r = 2 ∧ heightAt j o i u + 1 = j.s.process) := by omega
  have capture := (Ballots.active _ r b.room _).2 ⟨start,endTime⟩
  rw [bankStep b on day out call r,ite_eq_right notClose]
  unfold RoundCast.cast
  simp only [input b on day call,capture,ite_true,
    ite_eq_right (mt (placed start endTime i).1 priorEnd.not_gt),
    ite_eq_left ((echoes start endTime).2 fresh),
    show payloadStart j.s (utility j.s.next) = Wave.mouth j.s from rfl,
    beq_iff_eq, Nat.cast_inj]

theorem after (on : i < j.s.Q) (day : u ∈ Set.Icc lo hi)
    (out : t ∈ Set.Icc lo hi) (call : Gap15.producedAt j.A (point j o i) u t)
    (old : beginAge j.s r + 14*j.s.Q ≤ heightAt j o i u + 2) :
    bank r (memory a j o i t).votes % 4 =
      (if r = 2 ∧ heightAt j o i u + 1 = j.s.process then
        choose (memory a j o i u).votes else bank r (memory a j o i u).votes) % 4 := by
  rw [bankStep b on day out call r]
  suffices RoundCast.cast j.s (utility j.s.next) (port a j o i u) r =
      bank r (memory a j o i u).votes by rw [this]
  unfold RoundCast.cast
  simp only [input b on day call]
  split
  next h =>
    obtain ⟨op,cl⟩ := (Ballots.active j.s r b.room _).1 h
    rw [ite_eq_right (mt (placed op cl i).1 (by omega)),ite_eq_right (mt (echoes op cl).1 old.not_gt)]
  · rfl

end
end Gacs.Paper.Frontier.WorkBand.Crossing
