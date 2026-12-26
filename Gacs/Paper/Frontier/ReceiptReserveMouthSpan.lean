module

public import Gacs.Paper.Frontier.ReceiptReserveSignal
public import Gacs.Paper.Frontier.ReceiptStopped

/-! §§18.1–19.4. A receiver test interval bounded at a single date. Donors may differ in age and earlier history. Old stamps are bounded at the anchor only, before any possible stopping read. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot
open Loading
namespace Reserve
variable {D : Design} {δ : ℝ} {j : Stage D δ} {o x : ℤ}
  {pivot i n m : ℕ} {w u v t lo hi : Time} {d : Bool}

open Loading.Post Caller.Field ClearLine
namespace Mouth
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
  {δ : ℝ} (j : Stage a.design δ)
  {k : Bool} {lo hi start finish beginAt anchor cut base stop : Time} {head n : ℕ}
  {ink : Ribbon.Ink}
local notation "Donor" => Post.body j o (!k)

structure Agenda (j : Stage D δ) (o : ℤ) (lo hi : Time) (n : ℕ) (cut : Time) : Prop where
  large : 1024 ≤ j.s.plan.K
  margin : Live.margin j.s ≤ n
  warm : EarlyStrip.margin j lo ≤ cut
  last : cut ≤ hi
  inside : ∀ m, m < j.s.Q → n+1 < heightAt j o m cut ∧ heightAt j o m cut < j.s.compute

structure Calendar (j : Stage D δ) (o : ℤ) (lo hi : Time) (n : ℕ) (cut : Time) : Prop where
  large : 1024 ≤ j.s.plan.K
  margin : Live.margin j.s ≤ n
  warm : EarlyStrip.margin j lo ≤ cut
  last : cut ≤ hi
  inside : ∀ m, m < j.s.Q → n+1 < heightAt j o m cut ∧ heightAt j o m cut < j.s.compute
  listens : ∀ m, m < j.s.Q → (Post.memory j o m lo).latch.receiving = true

theorem Calendar.agenda {j : Stage D δ} (cal : Calendar j o lo hi n cut) :
    Agenda j o lo hi n cut :=
  ⟨cal.large,cal.margin,cal.warm,cal.last,cal.inside⟩

/-- Physical hypotheses up to the test date only. The lower bound on the sender age
is needed once, near the deadline. The source bits need only be stable at used pitches. -/
structure Span (j : Stage a.design δ) (o : ℤ) (lo : Time) (k : Bool) (n : ℕ)
    (start finish : Time) (head : ℕ) (beginAt anchor cut : Time) (ink : Ribbon.Ink) : Prop where
  path : Corridor a j o k start finish head beginAt cut
  first : lo ≤ beginAt
  entered : beginAt + j.s.high ≤ anchor
  till : anchor ≤ cut
  seed : ∀ m, m < j.s.Q → heightAt j o m anchor + 200*j.s.Q < Live.margin j.s
  age : Ready a j o k .age beginAt anchor cut
  flag : Ready a j o k .doomed beginAt anchor cut
  data : Ready a j o k .util beginAt anchor cut
  upper : ∀ m, m < j.s.Q → heightAt j (Post.body j o (!k)) m cut + Live.margin j.s ≤ j.s.process
  lower : ∀ m, m < j.s.Q → ∀ v ∈ Set.Icc anchor cut, n ≤ heightAt j o m v + 200*j.s.Q →
    Live.margin j.s < heightAt j (Post.body j o (!k)) m v
  aliveAt : ∀ m, m < j.s.Q → alive j o (!k) m anchor cut
  stable : ∀ m h, Post.uses j.s m h → unaltered j o (!k) m anchor cut h
    (ink m (Slot.box Slot.util h))

variable (path : Span a j o lo k n start finish head beginAt anchor cut ink)
include path

theorem transfer {f : Live.Field} (prior : Ready a j o k f beginAt anchor cut)
    (first : anchor ≤ base) (last : base ≤ cut) :
    Ready a j o k f beginAt base cut := by
  refine ⟨⟨prior.seed.1,?_⟩,prior.clear⟩
  intro m fit x lower t dates p hit own
  exact (prior.seed.2 m fit x lower t dates p hit own).trans
    (path.path.body.monotone (pitchIndex a j fit k)
      (path.path.warm.trans (le_self_add.trans path.entered)) first (last.trans path.path.last))

theorem donors (cal : Agenda j o lo hi n cut) :
    ∀ m < j.s.Q, heightAt j Donor m cut < j.s.process := by
  intro m ok
  have lower : 1024*j.s.Q ≤ Live.margin j.s := Nat.mul_le_mul_right _ cal.large
  have := (stages j.s).1
  have := path.upper m ok
  omega

end Mouth
end Reserve

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
