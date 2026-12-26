module

public import Gacs.Paper.Frontier.ReceiptReserveClaim

/-! §18.1. The home strip needs only the proved one-rim guard. The donor strip used for the relative rise may begin at another time. Separate prior stamp support from the actual ordering exception. -/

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

structure Corridor (j : Stage a.design δ) (o : ℤ) (k : Bool)
    (start finish : Time) (head : ℕ) (beginAt endAt : Time) : Prop where
  body : j.BodyStrip (Post.body j o (!k)) start finish head
  warm : EarlyStrip.margin j start ≤ beginAt
  last : endAt ≤ finish
  young : ∀ n, n < j.s.Q → Ballot.ageAt j (indices a j (Post.body j o (!k)) k n) endAt ≤ j.s.process
  rim : ∀ t ∈ Set.Icc beginAt endAt, Post.shutEnd j (Post.body j o (!k)) (!k) t
  tail : ∀ t ∈ Set.Icc beginAt endAt, Post.shutEnd j o k t
  prompt : ∀ x, MemberRun j.A x beginAt endAt → Quick j.A x beginAt endAt
  credit : creditLine a j (indices a j (Post.body j o (!k)) k) k .age beginAt endAt
  /-- The two rows have one color where they touch. -/
  hue : ∀ n, n+1 = j.s.Q → ∀ u ∈ Set.Icc beginAt endAt,
    (j.data (indices a j (Post.body j o (!k)) k n) u).core.val.color = (j.data (indices a j o k 0) u).core.val.color

def trouble (j : Stage a.design δ) (o : ℤ) (k : Bool) (f : Live.Field) (s e : Time) :=
  encounter a j (indices a j (Post.body j o (!k)) k) (indices a j o k) k f s e

theorem orientation (s : Level) (k : Bool) (on : i < s.Q) :
    Post.index s (!k) (Post.index s (!k) i) = i := by
  cases k <;> simp [Post.index];omega

include b

theorem homeFile (k : Bool) (init : lo ≤ beginAt) (span : beginAt ≤ endAt) (last : endAt ≤ hi) :
    File a j (indices a j o k) k beginAt endAt := by
  refine ⟨?_,fun _ on => inOrder a j on k⟩
  intro n on
  have ok := pitchIndex a j on k
  refine ⟨(b.run ok).during init span last,?_⟩
  intro t h
  have place := (Live.Mail.onto j.s k (i:=(n:ℤ)) ⟨by omega,by omega⟩).1
  have row := b.strip.rows t ⟨init.trans h.1,h.2.trans last⟩
  exact (atRow a j row ok).trans (Int.toNat_of_nonneg place)

theorem install (f : Live.Field) (init : lo ≤ beginAt) (span : beginAt ≤ endAt)
    (last : endAt ≤ hi) (run : Corridor a j o k start finish head beginAt endAt) :
    Route a j Donor Host k f beginAt endAt := by
  have send := asFile a j k run.body (le_self_add.trans run.warm) span run.last
  have listen := homeFile a j b k init span last
  exact asRoute a j k f send listen run.rim run.tail (run.credit.choice f) run.hue

end Reserve

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
