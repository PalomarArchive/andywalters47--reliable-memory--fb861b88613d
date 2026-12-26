module

public import Gacs.Paper.Frontier.ReceiptCoilFeeSweep

/-! §18.4. The nonfinal leading register can see a blank behind it only near the activation. After the last origin arrives no such pattern can recur before clearance. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Live.Mail Live.Mail.Drain
namespace Coil
open ClearLine Spool.Mark
set_option maxRecDepth 3200
set_option maxHeartbeats 600000
variable {s : Level} {S D : Type} {A : Scene s S D} {lo hi u v t w z : Time}
  {axis : ℤ → ℤ} {takeAt : ℤ → S → Option Token} {p b m : Token}
  {d q i y : ℤ} {book : Time → Sheet}
local notation "L" => lane A axis takeAt
local notation "H" => A.M.P.upper
variable (a : Sender A axis takeAt lo hi d q book)
include a

theorem Sender.brief (first : lo+2*H ≤ z) (free : L z (q-1)=none)
    (lit : BirthBy A axis takeAt lo z (q-1) w)
    (standby : ∀ x ∈ Set.Ico z w, L x (q-1)=none)
    (busy : ∀ x ∈ Set.Icc w t, L x (q-1)≠none)
    (seen : L t (q-1) = some p) (different : p.home ≠ d)
    (rear : L t (q-1-1) = none) (last : t ≤ hi) :
    t < w+4*(q.toNat:Time)*H := by
  by_contra! long
  have zle := (le_self_add.trans first : lo ≤ z)
  have zw : z < w := by obtain ⟨_,_,_,_,_,s,_⟩ := lit;exact s.1.trans_le s.2
  have width := a.span (zle.trans (zw.le.trans (le_self_add.trans (long.trans last))))
  have cost : propBy q d w H + (q.toNat:Time)*(2*H) ≤ t := by
    have dim : (q-1-d).toNat ≤ q.toNat := by omega
    refine le_trans ?_ long
    calc
      _ ≤ w+(q.toNat:Time)*(2*H)+(q.toNat:Time)*(2*H) := by unfold propBy;gcongr
      _ = _ := by ring
  obtain ⟨u,v,b,low,pay,date,post⟩ :=
    a.awake (i:=d) le_rfl (by omega) first free lit (le_self_add.trans (cost.trans last))
  have till := date.2.trans (le_self_add.trans cost)
  have home := post.home
  have since := zle.trans date.1.le
  have after : w ≤ v := by
    by_contra! tooSoon
    have silent := (a.log.data v ⟨since,till.trans last⟩).chart.clean le_rfl
      (by omega) (standby _ ⟨date.1.le,tooSoon⟩)
    exact Option.some_ne_none _ (post.mark.symm.trans silent)
  obtain ⟨wave,clear⟩ := a.pulseTail low post (till.trans last)
  have absent : ¬hit A axis takeAt q book b v t (q-1) := by
    rintro ⟨x,dates,switchAt,there,_⟩
    have same := a.stuck home (since.trans dates.1) switchAt there dates.2 last
      (fun y l r => busy y ⟨after.trans (dates.1.trans l),r⟩)
    exact different ((congrArg Token.home (Option.some.inj (seen.symm.trans same))).trans home)
  apply wave.rear clear (by omega) absent last _ rear
  intro miss
  refine wave.press clear (by omega) (by omega) miss ?_ last
  have dim : wind (q-1-1) b ≤ q.toNat := by unfold wind;omega
  exact (add_le_add date.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr dim) zero_le)).trans cost


end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

