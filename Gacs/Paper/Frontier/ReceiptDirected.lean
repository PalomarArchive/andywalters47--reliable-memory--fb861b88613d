module

public import Gacs.Paper.Frontier.ReceiptLeading
public import Gacs.Paper.Frontier.ReceiptRoute

/-! §18.1. Place the two files on the actual installation and derive both travel signs from the common body coordinate. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section
variable {both : Bool}

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
  {δ : ℝ} (j : Stage a.design δ) {x y : ℤ} {w u v t lo hi : Time} {k l : Bool} {f : Live.Field}

open Live.Mail
variable {loc : ℕ → ℤ} {i n : ℕ} {seed : Time}

open Loading
variable {o : ℤ} {pivot : ℕ}

def rank (j : Stage a.design δ) (o : ℤ) (k : Bool) (i : ℕ) :=
  point j o (Post.index j.s (!k) i)

theorem rankPlace (k : Bool) (on : i < j.s.Q) :
    (Post.index j.s (!k) i : ℤ) = Live.Mail.place j.s k i := by
  cases k <;> simp [Post.index,Live.Mail.place];omega

theorem memberFile
    (runs : ∀ i, i < j.s.Q → MemberRun j.A (point j o i) lo hi)
    (aligned : ∀ t ∈ Set.Icc lo hi, members j.r j.h o t) :
    File a j (rank a j o k) k lo hi := by
  constructor
  · intro i ok
    have small := Post.within (!k) ok
    refine ⟨runs _ small,?_⟩
    intro t dt
    exact (Caller.pitch a j (aligned t dt) small).trans (rankPlace a j k ok)
  intro i ok
  have back := Post.ahead j o (!k) ok
  unfold rank
  rw [←back]
  cases k <;> simp [Gap15.near,Ten.shift]

theorem fileFor (b : ReceiverSpan j o lo hi pivot both) :
    File a j (rank a j o k) k lo hi :=
  memberFile a j (fun _ on => b.run on) (fun t h => b.strip.rows t h)

theorem bodySeam (rear : File a j (rank a j (Post.body j o (!k)) k) k lo hi)
    (head : File a j (rank a j o k) k lo hi) (last : i+1 = j.s.Q)
    (hue : ∀ u ∈ Set.Icc lo hi, (j.data (rank a j (Post.body j o (!k)) k i) u).core.val.color =
      (j.data (rank a j o k 0) u).core.val.color) :
    Seam a j (rank a j (Post.body j o (!k)) k i) (rank a j o k 0) lo hi k := by
  have x := rear.members i (by omega)
  have y := head.members 0 (by omega)
  rw [(Live.Mail.leading _ _ _).mpr (show (i:ℤ) = (j.s.Q:ℤ)-1 by omega)] at x
  rw [(Live.Mail.trailing _ _ _).mpr (show ((0:ℕ):ℤ) = 0 by rfl)] at y
  refine ⟨x,y,?_,hue⟩
  have back := Post.across j o (!k)
  unfold rank
  rw [show i = j.s.Q-1 by omega,←back]
  cases k <;> simp [Gap15.near,Ten.shift]

theorem aheadClosed
    (blocked : ∀ u ∈ Set.Icc lo hi, Post.shutEnd j o (!k) u) :
    emptyBack a j (rank a j o k) k f lo hi := by
  intro u hu
  have no := blocked u hu
  unfold Live.incoming
  dsimp only
  have n :
      Live.path (Live.edge j.s (sight a j (rank a j o k 0) u).center.here
        ((sight a j (rank a j o k 0) u).side (!k)).here (!k)
        ((sight a j (rank a j o k 0) u).adjacent (!k))) true false = none := by
    by_contra q
    obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp q
    exact no (l:=b) hb
  rw [n];rfl

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

