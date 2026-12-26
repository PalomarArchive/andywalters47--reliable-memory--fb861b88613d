module

public import Gacs.Paper.Frontier.ReceiptReverseBirth

/-! §18.1. One strict age increment at the leading sender restarts a two-dwell exposure, even with old stamps of the same age and a nonempty channel at the beginning of the estimate. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Live.Mail Live.Mail.Drain
namespace ClearLine
variable {s : Level} {S D : Type} {A : Scene s S D} {lo hi u v t : Time}
  {axis : ℤ → ℤ} {takeAt : ℤ → S → Option Token}
  {p : Token} {q i : ℤ}

structure Stamps (A : Scene s S D) (axis : ℤ → ℤ) (takeAt : ℤ → S → Option Token)
    (lo hi : Time) (q : ℤ) (clock : ℤ → Time → ℕ) : Prop where
  forward : ∀ i, 0 ≤ i → i < q → ∀ u t, lo ≤ u → u ≤ t → t ≤ hi → clock i u ≤ clock i t
  written : ∀ i, 0 ≤ i → i < q → ∀ u t, lo ≤ u → t ≤ hi → PhysicalRead A (axis i) u t →
    lane A axis takeAt u i = none → ∀ p, lane A axis takeAt t i = some p → p.home = i →
      p.time = clock i u

def sameThrough (q : ℤ) (w H : Time) := w+H+20*(q.toNat:Time)*H+5*H

def renewedBy (q : ℤ) (d H : Time) := d+H+2530*(q.toNat:Time)*H+H

local notation "L" => lane A axis takeAt
variable {w d : Time} {clock : ℤ → Time → ℕ} (run : Service A axis takeAt lo hi q)
    (flame : Enabled A axis takeAt lo hi q)
    (cost : Charges A axis takeAt lo hi q) (stamp : Stamps A axis takeAt lo hi q clock)
    (size : 2 ≤ q) (quick : Quick A (axis (q-1)) lo hi)
include run flame cost stamp size quick

local notation "H" => A.M.P.upper

theorem fromRise (start : lo ≤ w) (slack : sameThrough q w H ≤ d)
    (raised : clock (q-1) (sameThrough q w H) < clock (q-1) d)
    (budget : renewedBy q d H ≤ hi) :
    ∃ b ∈ Set.Ioc (sameThrough q w H) (renewedBy q d H), Signal A axis takeAt hi (q-1) b := by
  let edge := sameThrough q w H
  have early : lo+H ≤ w+H := add_le_add_left start _
  have edgeLo : w+H+20*(q.toNat:Time)*H ≤ edge := le_self_add
  have left := (le_self_add.trans edgeLo).trans slack
  have right : d ≤ renewedBy q d H := le_self_add.trans (le_self_add.trans le_self_add)
  obtain ⟨r,h,clear⟩ := unmarked run flame size (i:=q-1) (by omega)
    (start.trans le_self_add) (edgeLo.trans (slack.trans (right.trans budget)))
  obtain ⟨u,v,_,du,after,endAt,call,empty,p,got,home⟩ :=
    firstLine run flame cost size (early.trans (left.trans le_self_add)) budget
  have before := lt_of_add_lt_add_right du
  have lower := (le_self_add.trans early).trans left
  have higher := stamp.forward (q-1) (by omega) (by omega) _ _ lower before.le
    (call.before.le.trans (endAt.trans budget))
  have new : clock (q-1) edge < p.time := (raised.trans_le higher).trans_eq
    (stamp.written (q-1) (by omega) (by omega) u v (lower.trans before.le) (endAt.trans budget)
      call empty p got home).symm
  have paid : r+5*H ≤ edge := add_le_add_left h.2 _
  have prior : ∀ y ∈ Set.Icc r edge, ∀ a,
      L y (q-1) = some a → a.home = q-1 → ¬clock (q-1) edge < a.time := by
    intro y yy a mark addr
    obtain ⟨z,m,l,_,whenAt,birth,_⟩ := bornAfter run (by omega) addr (early.trans h.1)
      yy.1 (yy.2.trans (slack.trans (right.trans budget))) (fun old => clear a old addr) mark
    have mz := whenAt.2.trans yy.2
    have last := slack.trans (right.trans budget)
    rw [stamp.written (q-1) (by omega) (by omega) _ _ l (mz.trans last)
      birth.began birth.vacant a birth.mark addr]
    exact not_lt_of_ge (stamp.forward (q-1) (by omega) (by omega) _ _ l
      (birth.began.before.le.trans mz) last)
  obtain ⟨b,bb,e⟩ := picked run size quick ((le_self_add.trans early).trans h.1)
    (fun a => clock (q-1) edge < a.time) paid prior
    (slack.trans (le_self_add.trans after.le)) (endAt.trans budget) ⟨p,got,home,new⟩
  exact ⟨b,⟨bb.1,bb.2.trans endAt⟩,e⟩

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime



