module

public import Gacs.Paper.Frontier.ReceiptReverseWindow
public import Gacs.Paper.Frontier.ReceiptNeighbors

/-! §18.1. Oriented sender and receiver files and their contact from the real body strips in either direction. Require full member rows on the relevant interval. -/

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

open Live.Mail Live.Mail.Drain
namespace ClearLine
variable {fromRow intoRow : ℕ → ℤ} {i : ℤ} {n : ℕ}

open Loading
variable {o : ℤ} {b e : Time} {pivot : ℕ}

theorem pinIndex (s : Level) (k : Bool) (on : n < s.Q) :
    Live.Mail.place s k n = (Post.index s (!k) n:ℤ) := by
  cases k <;> simp [Live.Mail.place,Post.index];omega

theorem markedPitch (on : n < j.s.Q) (k : Bool) :
    indices a j o k n = point j o (Post.index j.s (!k) n) := by
  unfold indices;rw [pinIndex _ _ on,Int.toNat_natCast];rfl

theorem atRow (row : members j.r j.h o t) (on : n < j.s.Q) :
    addr a j (Nineteen.place j.s o n) t = n := by
  let x := Nineteen.place j.s o n
  let h := headAt j.r j.h ⟨x,t⟩
  have m : h.kind = .member := (row.2.2 n on).2
  have law : Twelve.legal h.toHead := j.legal_read x t
  have z : innerAddr j.s h.addr := by simpa only [Twelve.legal,m] using law
  exact (Int.emod_eq_of_lt z.1 z.2).symm.trans (row.1.2 n on)

theorem inOrder (on : n+1 < j.s.Q) (k : Bool) :
    Gap15.near j.A (indices a j o k n) k = indices a j o k (n+1) := by
  rw [markedPitch a j (Nat.lt_of_succ_lt on),markedPitch a j on]
  have eq := Post.ahead j o (!k) on
  rw [←eq]
  cases k <;> simp [Gap15.near,Ten.shift]

theorem asFile (k : Bool) (strip : j.BodyStrip o b e pivot)
    (start : b ≤ lo) (span : lo ≤ hi) (last : hi ≤ e) :
    File a j (indices a j o k) k lo hi := by
  refine ⟨?_,fun _ on => inOrder a j on k⟩
  intro n on
  have ok := pitchIndex a j on k
  have time : ∀ t ∈ Set.Icc lo hi, t ∈ Set.Icc b e :=
    fun _ h => ⟨start.trans h.1,h.2.trans last⟩
  refine ⟨⟨j.ground,span,fun t h => ((strip.rows t (time t h)).2.2 _ ok).2,
    fun t h => strip.safe _ ok _ (time t h)⟩,?_⟩
  intro t h
  have place := (Live.Mail.onto j.s k (i:=n) ⟨by omega,by omega⟩).1
  exact (atRow a j (strip.rows _ (time t h)) ok).trans (Int.toNat_of_nonneg place)

theorem between (endAt : n+1 = j.s.Q) (k : Bool) :
    Gap15.near j.A (indices a j (Post.body j o (!k)) k n) k = indices a j o k 0 := by
  rw [markedPitch a j (show n < j.s.Q by omega),markedPitch a j (show 0 < j.s.Q by omega)]
  rw [show n = j.s.Q-1 by omega,←Post.across]
  cases k <;> simp [Gap15.near,Ten.shift]

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

