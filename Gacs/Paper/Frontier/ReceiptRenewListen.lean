module

public import Gacs.Paper.Frontier.ReceiptRenewOld
public import Gacs.Paper.Frontier.ReceiptFresh

/-! §19.4. A listening latch remains open until the local age reaches KQ. While still below it, every incoming stamp is dated by the local call or retains the previous local date. This holds even for malformed input offers. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot

open Live.Desk Loading Caller
namespace Reopen
open scoped Control
variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

def Listening (z : Latch) (n : ℕ) :=
  z.receiving = true ∧ ∀ d, (z.port d).atAge ≤ n

theorem clearAt (n : ℕ) : Listening {} n := ⟨rfl,fun _ => Nat.zero_le _⟩

theorem raised {u m : ℕ} {z : Latch} (ok : Listening z u) (h : u ≤ m) :
    Listening z m := ⟨ok.1,fun d => (ok.2 d).trans h⟩

theorem beforeMargin {x : Control.D s} (r : Bool → Offer) (z : Latch)
    (small : n < s.U) (early : x.core.val.age.val < Live.margin s) (cap : x.core.val.age.val ≤ n)
    (ok : Listening z n) : Listening (previous s x z r) n := by
  have bounded (p : Latch) (before : Listening p n) : Listening (Post.normalize s p) n := by
    refine ⟨(Post.flag _ _).trans before.1,?_⟩
    intro d
    rw [Post.storedTime,Post.storedAge (Store.holds s _ ((before.2 d).trans_lt small))]
    exact before.2 d
  unfold previous
  apply bounded
  split
  · have low : Live.stop s .guarded x.core.val.age.val z = false := by
      simp [Live.stop,early.not_ge,show (Reading.guarded == Reading.literal) = false from rfl]
    unfold Live.armedHear
    split
    · exact clearAt _
    unfold Live.hear
    split
    · exact ok
    rw [low]
    refine ⟨rfl,?_⟩
    intro d
    change ((z.port d).accept x.core.val.age.val (r d)).atAge ≤ n
    dsimp only [Heard.accept]
    split
    · exact cap
    exact ok.2 d
  exact clearAt _

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
  {x o : ℤ} {u w t lo hi b : Time} {i k : ℕ}
local notation "Bank" => Caller.bank a.frame j.n

end Reopen

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

