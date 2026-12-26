module

public import Gacs.Paper.Frontier.ReceiptReverseRows

/-! §18.1. The two old closed-path tests on the external edges block sending-lane admission and receiving-lane acknowledgements from outside the two files. The internal seam is active and adjoining. -/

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
variable {o : ℤ}

theorem rearClosed (shut : Post.shutEnd j o (!k) t) :
    (Live.incoming j.s (sight a j (indices a j o k 0) t) k false f).letter = none := by
  let v := Post.port j o (Post.index j.s (!k) 0) t
  let e := Live.edge j.s v.center.head (v.side (!k)).head (!k) (v.adjacent (!k))
  have gate : Live.path e true false = none := by
    by_contra off
    obtain ⟨m,h⟩ := Option.ne_none_iff_exists'.mp off
    exact shut h
  rw [markedPitch a j (show 0 < j.s.Q by have := (stages j.s).1;omega)]
  change (Live.incoming j.s (Live.ports v View.card) k false f).letter = none
  unfold Live.incoming
  change (match Live.path e true false with
    | none => (⟨none,0⟩ : Live.Read)
    | some l => ⟨((v.side (!k)).old.rack k l f).map (Live.stamped e), Live.track k l f⟩).letter = none
  rw [gate]

theorem terminalClosed (shut : Post.shutEnd j o k t) (endAt : n+1 = j.s.Q) :
    Live.forward j.s (sight a j (indices a j o k n) t) k true f = none := by
  let v := Post.port j o (Post.index j.s k 0) t
  let e := Live.edge j.s v.center.head (v.side k).head k (v.adjacent k)
  have closed : Live.path e true false = none := by
    by_contra off
    obtain ⟨m,h⟩ := Option.ne_none_iff_exists'.mp off
    exact shut h
  have gate : Live.path e false true = none := by
    revert closed;cases e <;> simp [Live.path]
  have same : Post.index j.s (!k) n = Post.index j.s k 0 := by
    cases k <;> simp [Post.index] <;> omega
  rw [markedPitch a j (show n < j.s.Q by omega),same]
  change (Live.path e false true).bind (fun b => (v.side k).old.rack k b f) = none
  rw [gate];rfl

theorem asRoute (k : Bool) (f : Live.Field)
    (sender : File a j (indices a j (Post.body j o (!k)) k) k lo hi)
    (receiver : File a j (indices a j o k) k lo hi)
    (left : ∀ t ∈ Set.Icc lo hi, Post.shutEnd j (Post.body j o (!k)) (!k) t)
    (right : ∀ t ∈ Set.Icc lo hi, Post.shutEnd j o k t)
    (ticket : creditLine a j (indices a j (Post.body j o (!k)) k) k f lo hi)
    (hue : ∀ n, n+1 = j.s.Q → ∀ u ∈ Set.Icc lo hi,
    (j.data (indices a j (Post.body j o (!k)) k n) u).core.val.color = (j.data (indices a j o k 0) u).core.val.color) :
    Route a j (indices a j (Post.body j o (!k)) k) (indices a j o k) k f lo hi := by
  refine ⟨sender,receiver,?_,fun t h => rearClosed a j (left t h),
    fun _ endAt t h => terminalClosed a j (right _ h) endAt,ticket⟩
  intro n endAt
  refine ⟨?_,?_,between a j endAt k,hue n endAt⟩
  · rw [←(Live.Mail.leading _ _ (n:ℤ)).mpr (by omega)]
    exact sender.members _ (by omega)
  rw [←(Live.Mail.trailing _ _ (0:ℕ)).mpr rfl]
  exact receiver.members _ (by omega)

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
