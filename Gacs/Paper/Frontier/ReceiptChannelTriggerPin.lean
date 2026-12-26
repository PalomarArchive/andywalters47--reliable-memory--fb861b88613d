module

public import Gacs.Paper.Frontier.ReceiptChannelBand

/-! §§18–20.7. VERIFIER #4309. Positive trigger-indexed target for Frontier.commonLatch. This branch consumes all initial hearings but does not require canonical encoding. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen Stage Stage.Ballot Stage.Pending
open Live.Mail Live.Mail.Drain ClearLine
open Loading Loading.Post Reserve Reserve.Mouth Caller.Field
namespace Channel
set_option maxRecDepth 3200
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
  {δ : ℝ} (j : Stage a.design δ) (o : ℤ) (lo hi : Time)

structure Touch (i n : ℕ) (k : Bool) (u start finish : Time) (head : ℕ)
    (beginAt base : Time) (ink : Ribbon.Ink) : Prop where
  run : Reserve.Run a j o lo hi i k start finish head beginAt u base u
  age : Reserve.Ready a j o k .age beginAt base u
  flag : Reserve.Ready a j o k .doomed beginAt base u
  data : Reserve.Ready a j o k .util beginAt base u
  aliveAt : Reserve.alive j o (!k) i base u
  young : ∀ m < j.s.Q, heightAt j (Post.body j o (!k)) m u < j.s.process
  safe : heightAt j o i u = n → Reserve.qualified j o (!k) i base u
  stable : ∀ bit, Post.uses j.s i bit →
    Reserve.unaltered j o (!k) i base u bit (ink i (Slot.box Slot.util bit))

/-- Direct, extended or expired side. All values at receipt are
derived from previous history. A withdrawal is allowed to expire after
the margin using the actual age of this particular old observation. -/
def Before (i n : ℕ) (u : Time) (d adj : Bool) (ink : Ribbon.Ink) :=
  (adj = true ∧ ∃ start finish head beginAt base,
    Touch a j o lo hi i n (!d) u start finish head beginAt base ink) ∨
  (adj = false ∧ ∃ r base h, (!r.k) = d ∧ Service a j r o i lo base u n h ink) ∨
  (adj = false ∧ Post.silentSince j o lo hi i d u ∧
    ∀ bit, Post.uses j.s i bit → ink i (Slot.box Slot.util bit) = false)

/-- A physical input for each pitch and each candidate old call date.
Only the used digit of the specified source band is consulted. -/
structure MapAt where
  tape : Bool → ℕ → Time → Ribbon.Ink
  tag : Bool → ℕ → Time → Bool

def MapAt.roll (p : MapAt) (read : ℕ → Time) (d : Bool) : Ribbon.Ink :=
  fun i => p.tape d i (read i) i

def MapAt.pin (p : MapAt) (j : Stage a.design δ) (read : ℕ → Time) (d : Bool) :=
  let x := fun i => p.tag d i (read i)
  Live.majority (x (controlPitch j 0)) (x (controlPitch j 1)) (x (controlPitch j 2))

def Supply (cut : Time) (n : ℕ) (p : MapAt) :=
  ∀ i, Preserve.watched j i → ∀ u t, Post.Read j o lo hi i u u t → t ≤ cut →
    (Post.memory j o i u).latch.receiving = true →
    (heightAt j o i u = n ∨ Live.stop j.s .guarded (heightAt j o i u) (Post.memory j o i u).latch = true) →
    (∀ d, Before a j o lo hi i n u d (p.tag d i u) (p.tape d i u)) ∨
    (heightAt j o i u ≠ n ∧ ∃ r base finish h, Guard a j r o i lo hi base finish u h)

def Switched (cut : Time) (read : ℕ → Time) :=
  ∀ i, Preserve.watched j i → ∃ t, Post.closingRead j o lo hi i (read i) (read i) t ∧
    switch j.h (point j o i) t ∧ t ≤ cut

end Channel

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

