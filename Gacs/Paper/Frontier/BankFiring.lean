module

public import Gacs.Paper.Frontier.BankPrice

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Banks
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Stage Stage.Ballot
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3800
set_option maxHeartbeats 1100000

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {lo hi t v q : Time}
    {i k pivot : ℕ} {r : Fin 3}

open Loading.Serving Pulse Pulse.BusRun
open scoped Control
variable (b : Stretch j o lo hi pivot)
variable {d e n u z l : ℕ}
open Parity.Height Cycle.Deposit

open Live.Protection
variable {s : Level} {x : Ten.Input j.U.S}

open Live.Recover

theorem pulled (l : fetch s r ≤ d) (h : d < reduceAt s r) :
    turn s r d i = Ribbon.requested s Slot.buffer resultSlot (d-fetch s r) i := by
  obtain ⟨bstart,bactive,btime,bcopy,bdormant,bread,bwait,bwrite,bend,bcombine,bfull,bpay,bpos⟩ := sequence s r
  rw [dispatch (by omega),routeAt,ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right l.not_gt,ite_eq_left h]


private theorem offsets {a b q w c m : ℕ}
    (m₁ : a + 2*q + 3*c < b) (h : m < c)
    (l : a + 2*q + 3*m ≤ w) (e : w < a + 2*q + 3*m + 3) :
    2*q+3*m ≤ w-a ∧ w-a < 2*q+3*(m+1) ∧
      (w-a = 2*q+3*m+1 ↔ w=a+2*q+3*m+1) ∧ a ≤ w ∧ w < b := by omega

theorem fireOnce {w : ℕ} (m : masked s r < reduceAt s r) (h : z < ranCost s)
    (left : lit s r+3*z ≤ w) (right : w < lit s r+3*z+3) :
    turn s r w i = if w=lit s r+3*z+1 then
      Ribbon.clipped s (Recover.panel s Access.fixed) Slot.buffer (Receiver.out resultSlot) z i
      else {} := by
  have tr := offsets (a:=fetch s r) (q:=s.Q) (b:=reduceAt s r) (c:=ranCost s) m h left right
  exact (pulled tr.2.2.2.1 tr.2.2.2.2).trans
    ((Ribbon.firing (s:=s) (z:=z) (i:=i) (t:=w-fetch s r) (l:=Slot.buffer)
      (b:=resultSlot) (by decide) (by decide) h tr.1 tr.2.1).trans
        (if_congr tr.2.2.1 rfl rfl))

end
end Gacs.Paper.Frontier.WorkBand.Banks
