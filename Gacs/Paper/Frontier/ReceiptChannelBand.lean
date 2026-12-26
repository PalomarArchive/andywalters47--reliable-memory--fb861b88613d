module

public import Gacs.Paper.Frontier.ReceiptChannelBandTime

/-! §§19.4, 20.7. Two distinct sender ages renew the open latch. Early or late age coverage then keeps all payload changes out of the stopping read. -/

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
variable {finish : Time}
variable (strip : Stretch j o lo hi pivot) (on : i < j.s.Q)
  (passage : Guard a j r o i lo hi base finish endAt h)
  (last : endAt ≤ hi) (young : heightAt j o i endAt < j.s.compute)

private theorem openGate {s : Level} {x : Latch} (on : x.receiving = true)
    (lease : Lease s n d none x) :
    (x.port d).age.isSome = true ∧ n < (x.port d).atAge + Live.quiet s ∧
      Live.safe s (x.port d).age = false ∧ Live.stop s .guarded n x = false := by
  obtain ⟨hit,cold,paid⟩ := lease on
  have recent := paid.resolve_right (fun e => by rw [←e] at hit;contradiction)
  have excluded : Live.safe s (x.port d).age = false := by
    cases eq : (x.port d).age with
    | none => rw [eq] at hit;contradiction
    | some α =>
      have left := (cold α eq).1
      simp [Live.safe]
      unfold outside at left
      omega
  refine ⟨hit,recent,excluded,Bool.eq_false_iff.mpr ?_⟩
  intro close
  have read := (Post.stampedBounds close).2 d
  have same : (Post.frozen s n x).port d = x.port d := by
    simp [Post.frozen,Live.candidate,Live.stale,recent.not_ge]
  rw [same,excluded] at read
  contradiction

end Channel

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
