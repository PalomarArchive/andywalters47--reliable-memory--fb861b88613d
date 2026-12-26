module

public import Gacs.Paper.Frontier.ReceiptDirected

/-! §18.1. The leading address of a pair of real oriented rows. Initial vacancies refer to the indicated mail field only. Silence is a one-dwell initialization condition, not a conclusion about a later repeat. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
  {δ : ℝ} (j : Stage a.design δ) {x y : ℤ} {w u v t lo hi : Time} {k l : Bool} {f : Live.Field}

open Live.Mail
variable {loc : ℕ → ℤ} {i n : ℕ} {seed : Time}

open Loading
variable {o : ℤ} {pivot : ℕ}

structure Pair (o : ℤ) (k : Bool) (f : Live.Field) (lo seed hi : Time) : Prop where
  receiver : File a j (rank a j o k) k lo hi
  sender : File a j (rank a j (Post.body j o (!k)) k) k lo hi
  quick : ∀ y, MemberRun j.A y lo hi → Quick j.A y lo hi
  early : lo+j.s.high ≤ seed
  budget : seed+2*j.s.high+(j.s.Q:Time)*(2*j.s.high) ≤ hi
  silent : ∀ n, n < j.s.Q → ∀ t ∈ Set.Icc lo seed,
    (Post.memory j o n t).rack k true f = none ∧
    (Post.memory j (Post.body j o (!k)) n t).rack k false f = none
  running : ∀ n, n < j.s.Q → ∀ t ∈ Set.Ioc seed hi,
    heightAt j (Post.body j o (!k)) n t < j.s.growing
  closed : ∀ u ∈ Set.Icc lo hi, Post.shutEnd j (Post.body j o (!k)) (!k) u
  credit : creditLine a j (rank a j (Post.body j o (!k)) k) k f lo hi
  /-- The two rows have one color where they touch. -/
  hue : ∀ i, i+1 = j.s.Q → ∀ u ∈ Set.Icc lo hi, (j.data (rank a j (Post.body j o (!k)) k i) u).core.val.color =
    (j.data (rank a j o k 0) u).core.val.color

variable (pair : Pair a j o k f lo seed hi)
include pair

theorem prepared : ReadyRow a j (rank a j o k) k f lo seed hi :=
  ⟨pair.receiver,pair.early,
    fun _ n _ h => (pair.silent _ (Post.within (!k) n) _ h).1,
    fun _ n => pair.quick _ (pair.receiver.members _ n).run⟩

theorem activated :
    Active a j (rank a j (Post.body j o (!k)) k) k f lo seed hi := by
  refine ⟨⟨pair.sender,pair.early,fun _ n _ h => (pair.silent _ (Post.within (!k) n) _ h).2,
    aheadClosed a j pair.closed,pair.credit⟩,
    fun _ n => pair.quick _ (pair.sender.members _ n).run,
    fun _ n _ h => pair.running _ (Post.within (!k) n) _ h,?_⟩
  intro i last
  exact ⟨_,bodySeam a j pair.sender pair.receiver last (pair.hue i last),(prepared a j pair).quiet _
    (by omega) _ ⟨le_self_add.trans pair.early,le_rfl⟩⟩

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
