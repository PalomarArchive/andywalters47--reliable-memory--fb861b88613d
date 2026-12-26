module

public import Gacs.Paper.Frontier.ReceiptChannelHearLease

/-! §19.4. The live age at a physical deadline comes from an actual donor observation. A repeated age has exactly the same value after normalization. -/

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
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
  {δ : ℝ} {j : Stage a.design δ} {r : Line} {f : Live.Field}
  {o h : ℤ} {i n pivot : ℕ} {lo hi w v t u y cut base endAt : Time}
  {d : Bool} {p : Token} {ink : Ribbon.Ink}
local notation "q" => r.q j.s
local notation "site" => r.site
local notation "k" => r.k
local notation "Bank" => Caller.bank a.frame j.n
local notation "X" => sight a j
variable (strip : Stretch j o lo hi pivot) (on : i < j.s.Q)
  (serv : Service a j r o i lo base endAt n h ink)
  (last : endAt ≤ hi) (young : heightAt j o i endAt < j.s.compute)

def Shows {D : Design} {ε : ℝ} (j : Stage D ε) (x : ℤ) (base endAt : Time)
    (age : Option ℕ) :=
  ∃ m ∈ Set.Icc base endAt, age = some (ageAt j x m)

theorem showsNext {D : Design} {ε : ℝ} {j : Stage D ε} {x : ℤ} {z : Ten.Input View}
    (pre : z.center.head.age < j.s.compute)
    (now : (Post.offer j.s z d).age ≠ none →
      Shows j x base endAt (Post.offer j.s z d).age)
    (old : (Post.offer j.s z d).age = none → z.center.old.latch.receiving = true →
      Shows j x base endAt (z.center.old.latch.port d).age) :
    (Post.snapshot j.s z).receiving = true →
      Shows j x base endAt ((Post.snapshot j.s z).port d).age := by
  intro listening
  obtain ⟨prev,rise⟩ := Post.entered pre listening
  rw [rise,Post.retainedAge]
  have eq : Shows j x base endAt (Post.accepts j.s z d).age := by
    cases h : (Post.offer j.s z d).age with
    | none => simpa [Post.accepts,Heard.accept,h] using old h prev
    | some α =>
      have same := now (by simp [h])
      rw [h] at same
      have picked : (Post.accepts j.s z d).age = some α := by
        unfold Post.accepts Heard.accept
        rw [h]
        simp only [Option.isSome_some,Bool.true_and,bne_iff_ne]
        split <;> grind
      exact picked.symm ▸ same
  obtain ⟨m,good,hit⟩ := eq
  refine ⟨m,good,?_⟩
  change (Post.accepts j.s z d).age.map (Post.rawAge j.s) = _
  rw [hit,Option.map_some,Post.storedAge (Store.holds _ _ ?_)]
  have small : ageAt j x m < j.s.U := (j.A.F (j.h x m)).age.isLt
  omega

end Channel

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

