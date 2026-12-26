module

public import Gacs.Paper.Frontier.ReceiptCoilReopen

/-! §18.4. After any empty lead, arbitrary stale undelivered traffic permits another empty switch within 116 extended lengths. -/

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
def nextBy (q : ℤ) (z h : Time) := z+116*(q.toNat:Time)*h

omit a in
theorem wholeSweep {h : Time} (size : 2 ≤ q) (floor : 0 ≤ i) :
    sentBy q i z h ≤ z+56*(q.toNat:Time)*h := by
  have margin := leaseSlack size h
  have width : (q-1-i).toNat ≤ q.toNat := by omega
  unfold sentBy launchBy readyAt
  calc
    _ ≤ z+52*(q.toNat:Time)*h+2*((q.toNat:Time)*h)+(q.toNat:Time)*(2*h) := by gcongr
    _ = _ := by ring

theorem Sender.nextClear (release : ClearTail A axis takeAt lo hi d q)
    (early : lo+2*H ≤ z) (free : L z (q-1)=none) (room : nextBy q z H ≤ hi) :
    ∃ v ∈ Set.Ioc z (nextBy q z H), switch A.h (axis (q-1)) v ∧ L v (q-1)=none := by
  have base : z ≤ nextBy q z H := le_self_add
  have width := a.span (le_self_add.trans (early.trans (base.trans room)))
  have cost := wholeSweep (q:=q) (h:=H) (z:=z) (by omega) width.1
  have all : drainDate q (sentBy q d z H) H ≤ nextBy q z H := by
    calc
      _ ≤ (z+56*(q.toNat:Time)*H)+60*(q.toNat:Time)*H := add_le_add_left cost _
      _ = _ := by unfold nextBy;ring
  obtain ⟨u,w,p,earlier,_,⟨later,paid⟩,post⟩ :=
    a.sweep le_rfl (by omega) early free (le_self_add.trans (all.trans room))
  have last : drainDate q w H ≤ nextBy q z H := (add_le_add_left paid _).trans all
  obtain ⟨wave,clear⟩ := a.pulseTail earlier post (le_self_add.trans (last.trans room))
  obtain ⟨v,⟨wv,vt⟩,out⟩ := a.clearAgain release post.home wave clear (last.trans room)
  exact ⟨v,⟨later.trans wv,vt.trans last⟩,out⟩

theorem Sender.advance (release : ClearTail A axis takeAt lo hi d q)
    (early : lo+2*H ≤ z) (zw : z ≤ w) (free : L z (q-1)=none) (room : nextBy q w H ≤ hi) :
    ∃ v ∈ Set.Ioc w (nextBy q w H), L v (q-1)=none := by
  have base : w ≤ nextBy q w H := le_self_add
  have dim := a.span (le_self_add.trans (early.trans (zw.trans (base.trans room))))
  have run := a.run (q-1) (by omega) (by omega)
  let U := {u | u ≤ w ∧ switch A.h (axis (q-1)) u ∧ L u (q-1) = none}
  have F : U.Finite := (run.ground.regular.finite _ w).subset fun _ h => ⟨h.1,h.2.1⟩
  have R := F.insert z
  have start : z ∈ insert z U := Set.mem_insert _ _
  have N : R.toFinset.Nonempty := ⟨z,R.mem_toFinset.mpr start⟩
  let t := R.toFinset.max' N
  have top : t ∈ insert z U := R.mem_toFinset.mp (Finset.max'_mem _ _)
  have bound : ∀ y, y ∈ insert z U → y ≤ t :=
    fun _ h => Finset.le_max' _ _ (R.mem_toFinset.mpr h)
  have spec : t ≤ w ∧ L t (q-1)=none := by
    rcases top with h|h
    · rw [h];exact ⟨zw,free⟩
    exact ⟨h.1,h.2.2⟩
  have budget : nextBy q t H ≤ nextBy q w H := add_le_add_left spec.1 _
  obtain ⟨v,⟨after,paid⟩,sw,blank⟩ := a.nextClear release (early.trans (bound _ start))
    spec.2 (budget.trans room)
  have later := lt_of_not_ge (fun h => after.not_ge (bound _ (.inr ⟨h,sw,blank⟩)))
  exact ⟨v,⟨later,paid.trans budget⟩,blank⟩


end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
