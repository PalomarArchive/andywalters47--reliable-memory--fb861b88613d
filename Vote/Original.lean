module

public import Vote.Copy
public import Gacs.Paper.Frontier.ChargeBurst

/-! CLAUDE_1, 22 December 2026. The lab's ChargeOriginal for a general recovery window. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Charge.Any
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Stage Stage.Ballot Stage.Pending Shelter
open Live Live.Access Live.Parity Live.Parity.Height
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 1800000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val}
  {e : j.RecoveryWindow} {s : Level} {k r : Fin 3}


open Banks.Patch
variable {h : Plan e} {i : ℕ} {u t v : Time} {bit value : Bool} {m : Fin 3}

open Live.Desk
variable {z₀ : Ten.Input j.U.S} {p : Banks.Place j.s} {d : Banks.Digit j.s (picked g).degree}

def drawCode (h : Plan e) :=
  (packet (picked g) j).code.encode (Banks.group (picked g) j (Banks.impulse j.s (coin h)))

theorem draws (dry : ¬risk e (h.ca 2) (h.cb 2))
    (paid : Holds h (Banks.column p d)) :
    ∃ t, Path h (Banks.column p d) t ∧ (∀ k, t < h.pa k) ∧
      age e (Banks.column p d) t = Banks.start j.s none + Pulse.fee j.s ∧
      (mem e (Banks.column p d) t).narrow (Slot.box drawSlot (Banks.upper p)) =
        Banks.atBit (picked g) j p d (drawCode h) := by
  let i := Banks.column p d
  let l := Banks.start j.s none + Pulse.fee j.s
  let u := Caller.Field.moment (picked g) j e.y (h.ca 2) (h.cb 2) i l
  have on : i < j.s.Q := Banks.below (picked g) j p d
  have z := roundZone h dry
  have first : Banks.openAt j.s 2 ≤ l := by simp only [l,Banks.start];omega
  have last : l ≤ Banks.openAt j.s 2 + 2*Pulse.fee j.s := by simp only [l,Banks.start];omega
  have q := (Banks.Patch.ticks (picked g) j z).cut i on l first last
  have date : u ∈ Set.Icc (h.ca 2) (h.cb 2) := q.1
  have stamp : heightAt j e.y i u = l := q.2.1
  have word := writeDraw (picked g) j z
  have out := Banks.test (picked g) j
    (Banks.row (picked g) j e.y (h.ca 2) (h.cb 2) l) drawSlot p d
  have physical := Banks.rowOn (picked g) j (o:=e.y) (lo:=h.ca 2) (hi:=h.cb 2) (i:=i)
    (d:=l) (Banks.store drawSlot (Banks.slotBound none) (Banks.upper p))
  exact ⟨u,begins 2 on paid dry date (first.trans_eq stamp.symm),
    fun k => date.2.trans_lt (beforePass h 2 k),stamp,
    (out.trans physical).symm.trans (congrArg (Banks.atBit (picked g) j p d) word)⟩

theorem holdDraw (both : Joined h i bit value m u) (path : Path h i t)
    (written : age e i t = Banks.start j.s none + Pulse.fee j.s)
    (le : t ≤ v) (last : v < h.summit) (hi : age e i v ≤ Crossing.tallyAt j.s) :
    (mem e i v).narrow (Slot.box drawSlot bit) =
      (mem e i t).narrow (Slot.box drawSlot bit) := by
  let key := Slot.box drawSlot bit
  refine path.advance le last (fun _ x => x.narrow key = (mem e i t).narrow key) rfl ?_
  intro q dq n y _ _ move old
  refine Eq.trans ?_ old
  rcases lt_or_ge (age e i q) j.s.process with before|after
  · have low := written.symm.le.trans (path.mono _ _ le_rfl dq.1 (dq.2.trans last).le)
    exact move.stored (funded j) path.on (picked g).scale none bit low before
  have day : u ≤ q := by
    by_contra! early
    exact both.day.not_ge (after.trans (path.mono _ _ dq.1 early.le both.path.before.le))
  have live := (both.atTime day (dq.2.trans last)).live after
  exact move.preserved path.on (picked g).scale live (Crossing.funded (picked g) j)
    ⟨bit,.inr rfl⟩ after ((path.mono _ _ dq.1 dq.2.le last.le).trans hi)


end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Charge.Any
