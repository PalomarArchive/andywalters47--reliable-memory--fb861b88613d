module

public import Gacs.Paper.Frontier.ReceiptDeadline

/-! §19.4. At any interior deadline the actual switch stepping over that age can be identified. A local quiet-window test before it implies a closed latch independently of whether a previous close has occurred. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section
variable {both : Bool}
open Fourteen Fifteen Stage Stage.Ballot
open Systematic
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

open Caller.Field
namespace Post

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
variable (b : ReceiverSpan j o lo hi pivot both) (on : i < j.s.Q)

variable {n : ℕ} {v : Time}

def marks (j : Stage D δ) (o : ℤ) (lo hi : Time) (i n : ℕ) (endAt : Time) :=
  ∀ ⦃w u t⦄, Read j o lo hi i w u t → t ≤ endAt →
    ∀ d, permitted j.s n (heightAt j o i u) (offer j.s (port j o i u) d)

include b on

theorem timed (beginAt : heightAt j o i lo < n)
    (under : n+1 < j.s.compute) :
    ∃ u v, Read j o lo hi i u u v ∧ heightAt j o i u = n ∧ heightAt j o i v = n+1 := by
  have late := b.past on
  let x := point j o i
  have life : MemberRun j.A x lo hi := b.run on
  have last : n < ageAt j x hi := lt_trans (Nat.lt_of_succ_lt under)
    (Nat.lt_of_succ_le late)
  obtain ⟨u,v,first,tail,call,before,after,_⟩ := sourceAt life
    (Ballot.notCut b.strip on b.time) n 0 (fun _ => ()) (fun _ => ()) (by
      intro g i l change
      obtain ⟨w,act,eq⟩ := PairGrid.active (A:=j.A) g life l change
      exact ⟨w,act,eq,fun _ => (ite_self _).symm⟩)
    beginAt last
  exact ⟨u,v,⟨first.le,call.before,tail,call,rfl,
    (show heightAt j o i u = n from before).trans_lt (Nat.lt_of_succ_lt under)⟩,before,after⟩

end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading

