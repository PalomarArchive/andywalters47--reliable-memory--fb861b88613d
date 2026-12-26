module

public import Gacs.Paper.Frontier.BankLock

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

def origin (b : Bool) := if b then drawSlot else Slot.hold
def localTo (b : Bool) := if b then Slot.buffer else markedSlot

theorem copyBits (b bit : Bool) :
    clearAt copyPair (Slot.box (origin b) bit) ∧
    copyPair.action (Slot.box (localTo b) bit) =
      .copy (none,Slot.box (origin b) bit) := by
  cases b <;> cases bit <;> exact ⟨⟨rfl,rfl,rfl⟩,rfl⟩

theorem opening (l : enter s r + (visit s 0).gap ≤ d) (h : d < duplex s r) :
    turn s r d i = copyPair := by
  rw [dispatch ((Nat.le_add_right _ _).trans l),routeAt,ite_eq_right l.not_gt,ite_eq_left h]

theorem distance (s : Level) (r : Fin 3) :
    s.compute ≤ opened s ∧ opened s < duplex s r ∧ duplex s r ≤ leave s r := by
  obtain ⟨bstart,bactive,btime,bcopy,bdormant,bread,bwait,bwrite,bend,bcombine,bfull,bpay,bpos⟩ := sequence s r
  omega

variable (arm : Crossing.received a j o lo hi false)
include b arm
theorem afterRepair (on : i < j.s.Q) (early : initial k) (dt : t ∈ Set.Icc lo hi)
    (left : opened j.s ≤ heightAt j o i t) (right : heightAt j o i t < Crossing.tallyAt j.s) :
    plane j o t i k = atProcess a j o lo hi i k := by
  have seq := sequence j.s 0
  have pos := original _ early
  have h : external k ∧ guardedPin k ∧ (k < 10 ∨ 16 ≤ k) := by
    obtain ⟨bit,g|g⟩ := early <;> subst k <;> cases bit <;> unfold external guardedPin <;> decide
  refine Eq.trans (within a j b on pos (d:=opened j.s) (seq.start.trans seq.active) le_rfl
    (unbroken a j b on h.2.1 le_rfl (Nat.le_succ _)
      (fun r _ => ⟨.inl h.1,skipOther k h.2.2 h.2.1 r⟩)) dt left right) ?_
  exact retained a j b on pos seq.start (left.trans right.le) seq.active (baseQuiet a j b arm on early)

theorem copied (r : Fin 3) (useDraw bit : Bool) (on : i < j.s.Q) :
    row a j o lo hi (duplex j.s r) i (Slot.box (localTo useDraw) bit) =
      atProcess a j o lo hi i (Slot.box (origin useDraw) bit) := by
  let k := Slot.box (localTo useDraw) bit
  let u := Slot.box (origin useDraw) bit
  have ok : own k := by unfold k own localTo; cases useDraw <;> cases bit <;> decide
  have inc : initial u := ⟨bit,by cases useDraw; exact Or.inl rfl;exact Or.inr rfl⟩
  obtain ⟨bstart,bactive,btime,bcopy,bdormant,bread,bwait,bwrite,bend,bcombine,bfull,bpay,bpos⟩ := sequence j.s r
  have h := distance j.s r
  have pp : duplex j.s r-1+1 = duplex j.s r := by omega
  obtain ⟨q,v,left,right,call,d,w⟩ := justAfter a j b (d:=duplex j.s r - 1) on ok
    (by omega) (by omega)
  rw [pp] at w
  have f := service a j b (p:=r) i on q v left right call (by omega) (by omega)
  rw [opening (by omega) (by omega)] at f
  rw [show Slot.box (localTo useDraw) bit = k from rfl,w,f k ok rfl rfl,
    show copyPair.action k = Act.copy (none,u) from (copyBits useDraw bit).2]
  change operand _ (none,u) = _
  rw [ground _ (original _ inc) rfl,(observed a j b on left right call).old]
  exact afterRepair a j b arm on inc ⟨left.le,call.before.le.trans right⟩ (by omega) (by omega)

theorem onBuffer (r : Fin 3) (useDraw : Bool)
    (toRead : duplex j.s r ≤ d) (endRead : d ≤ Crossing.tallyAt j.s)
    (last : useDraw = false → r = 2) (reader : useDraw = true → d ≤ leave j.s r)
    (on : i < j.s.Q) (bit : Bool) :
    row a j o lo hi d i (Slot.box (localTo useDraw) bit) =
      atProcess a j o lo hi i (Slot.box (origin useDraw) bit) := by
  let k := Slot.box (localTo useDraw) bit
  have key : guardedPin k ∧ 16 ≤ k := by
    unfold guardedPin k localTo;cases useDraw <;> cases bit <;> decide
  have p := distance j.s r
  refine Eq.trans (retained a j b on (freeKey key.1) (by omega) endRead toRead ?_)
    (copied a j b arm r useDraw bit on)
  intro q v l h call left right
  obtain ⟨bstart,bactive,btime,bcopy,bdormant,bread,bwait,bwrite,bend,bcombine,bfull,bpay,bpos⟩ := sequence j.s r
  apply unchangedAt a j (late a j b on l h call (p.2.1.le.trans left) (by omega)) (freeKey key.1)
  rcases lt_or_ge (heightAt j o i q) (leave j.s r) with inPass|after
  · have low : enter j.s r ≤ heightAt j o i q := by omega
    rw [running low inPass,dispatch low]
    exact onceQuiet a.scale on key.1 (.inr left) (skipOther _ (.inr key.2) key.1 r)
  have f : r = 2 := last (by cases useDraw; rfl;have := reader rfl;omega)
  rw [f,(cutTwo _ r).1] at after
  exact lateQuiet _ _ after (right.le.trans endRead) key.1

end
end Gacs.Paper.Frontier.WorkBand.Banks
