module

public import Gacs.Paper.Frontier.ReceiptChannelOriginTrace

/-! §18.1. Match the masked terminal address to the correct unrolled predecessor, even when the terminal immediately follows a nonmember. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen Stage Stage.Ballot
open Live.Mail Live.Mail.Drain ClearLine
namespace Channel
set_option maxRecDepth 3200
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
  {δ : ℝ} {j : Stage a.design δ} {r : Line} {f : Live.Field}
  {i y : ℤ} {lo hi w u t : Time} {p b : Token}
local notation "q" => r.q j.s
local notation "turn" => r.land j.s
local notation "X" => sight a j
local notation "L" => row a j r f
local notation "k" => r.k
local notation "cells" => r.site
local notation "sites" => r.inside j.s
local notation "codeAt" => r.parcel j.s true
open Reserve.Bus Loading.Post
local notation "Bank" => Caller.bank a.frame j.n
variable {v T : Time} {h : ℤ}

theorem beforeOffer (path : Survey a j r f lo hi) (ok : Valid a j r f u)
    (lower : (r.L:ℤ) ≤ h) (high : h < q) (start : lo ≤ u) (last : t ≤ hi)
    (d : PhysicalRead j.A (cells (q+h)) u t)
    {stamp : Live.Stamp} {ref : Ref}
    (got : Live.addressed j.s .guarded (X (cells (q+h)) u) k f = some (stamp,ref)) :
    ∃ b, L u (q+h-1) = some b ∧ b.home = h ∧ codeAt b = stamp ∧
      ref = (some (!k),Live.track k (turn (q+h-1)) f) := by
  have width := (stages j.s).1
  have dim : 210 ≤ q := by unfold Line.q;omega
  let z := q+h
  have on : sites z := ⟨by unfold z;omega,by unfold z;omega⟩
  have back : (r.L:ℤ) < z := by unfold z;omega
  have far : q + r.L ≤ z := by unfold z;omega
  have leg := lastHalf r j.s far
  have bank := comesFrom path on start last d back ok
  rw [leg] at bank
  let v := X (cells z) u
  change Live.addressed j.s .guarded v k f = _ at got
  have source : (Live.incoming j.s v k true f).letter = write r j.s true (L u (z-1)) := bank.1
  have reg : (Live.incoming j.s v k true f).bank = Live.track k (turn (z-1)) f := bank.2
  cases e : L u (z-1) with
  | none =>
    rw [e] at source
    simp [Live.addressed,show (Reading.guarded == Reading.literal) = false by rfl,source,write] at got
  | some b =>
    rw [e] at source
    change (Live.incoming j.s v k true f).letter = some (codeAt b) at source
    simp [Live.addressed,show (Reading.guarded == Reading.literal) = false by rfl,source,reg] at got
    have atCell : v.center.here.addr = Mail.place j.s k (r.loc j.s z) :=
      (here path on start last d).2.2.1
    have target : v.center.here.addr = ((codeAt b).target:ℤ) := got.1.2
    rw [atCell,truth ok.range e,Mail.unique,spot,leg,ite_eq_left rfl] at target
    refine ⟨b,rfl,?_,got.2.1,got.2.2.symm⟩
    unfold z at target;omega

end Channel

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
