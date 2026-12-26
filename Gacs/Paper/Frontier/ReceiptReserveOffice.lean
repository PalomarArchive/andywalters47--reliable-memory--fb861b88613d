module

public import Gacs.Paper.Frontier.ReceiptReserveLock

/-! §§18.1–19.4. Usable sending interval. A pre-Process cut on the donor and a pre-Compute receiver gate pay every intermediate routing call via the physical age bounds. -/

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


open Caller.Field Loading.Post
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
variable (b : Stretch j o lo hi pivot) (on : i < j.s.Q)

open ClearLine Caller.Field
variable {k : Bool} {f : Live.Field} {base stop edge start finish : Time} {n : ℕ}
local notation "Donor" => indices a j (Post.body j o (!k)) k
local notation "Host" => indices a j o k

variable {beginAt endAt : Time} {head : ℕ}

variable (service : Run a j o lo hi i k start finish head beginAt endAt base stop)
open Live.Mail Live.Mail.Drain
local notation "Pin" => Drain.offset j.s true n-1
local notation "Timeline" => journal a j Donor Host k f
include b on service

omit on in
theorem beforeEnd (gate : Post.Gate j o lo hi i v)
    (atGate : endAt ≤ v) (donors : ∀ m < j.s.Q, heightAt j (Post.body j o (!k)) m endAt <
      j.s.process) : inTime a j Donor Host base endAt := by
  intro p pos u hu
  obtain ⟨n,l,ok,rfl⟩ := splitPos a j pos
  rw [atPitch a j ok l]
  have first := (windowDates a j service).1.trans hu.1
  cases l
  · have h := service.path.body.monotone (pitchIndex a j ok k)
      (service.path.warm.trans first) hu.2 service.path.last
    have early : Ballot.ageAt j (Donor n) endAt < j.s.process := by
      rw [markedPitch a j ok]
      exact donors _ (Post.within _ ok)
    exact h.trans_lt early
  change Ballot.ageAt j (Host n) u < j.s.process
  rw [markedPitch a j ok]
  have inHost := Post.within (!k) ok
  have h := Post.earlier a j b inHost (service.first.trans first) (hu.2.trans atGate)
    gate.time.2 (gate.early _ inHost)
  exact h.trans (stages j.s).2.2.1

end Reserve

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

