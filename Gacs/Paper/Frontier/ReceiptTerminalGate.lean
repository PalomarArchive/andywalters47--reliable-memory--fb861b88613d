module

public import Gacs.Paper.Frontier.ReceiptDrainOperands

/-! §18.1. Match a terminal on the directed lane with precisely the receiving slot tested by the actual switch, including across a colony seam. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Live.Mail Live.Mail.Drain
namespace ClearLine
variable {s : Level} {k l : Bool} {f : Live.Field} {z i : ℤ} {c : Ten.Input Card}
  {x : Lane} {p : Token}

private theorem endPosition (side : facing s c k = .touching) :
    (c.side k).here.addr = Live.endAddr s (!k) := by
  unfold facing edge at side
  dsimp only at side
  split at side
  · contradiction
  split at side
  · contradiction
  split at side
  · rename_i test
    have h := test.2.2
    cases k <;> simp [dir] at h ⊢ <;> omega
  split at side <;> contradiction

private theorem internalPosition (side : facing s c k = .same) :
    (c.side k).here.addr = c.center.here.addr + dir k := by
  unfold facing edge at side
  dsimp only at side
  split at side
  · contradiction
  split at side
  · assumption
  split at side
  · contradiction
  split at side <;> contradiction

variable (viewed : Motion s k l c f z i x)
include viewed

theorem completedAhead (seen : x (i+1) = some p) (last : i+1 = (s.Q:ℤ)+p.home) :
    nextReceipt s .guarded c k l f = true := by
  have b := legalHome viewed.scope seen
  have on : outLane s i = true := decide_eq_true (by have := b.1;omega)
  have out : Live.forward s c k l f = some (Drain.packet s k true p) := by
    rw [viewed.out,on,seen];rfl
  have enter : (l || (match facing s c k with | .touching | .extended => true | _ => false)) = true ∧
      (c.side k).here.addr = Live.Mail.place s k p.home := by
    have a := viewed.slot
    cases l
    · have moved := viewed.seam (by rw [seen];simp) p
      rw [on] at moved
      have side : facing s c k = .touching := by
        cases e : facing s c k with
        | touching => rfl
        | same | absent | extended => rw [e] at moved; cases moved
      have own : p.home = 0 := by
        have := viewed.pitch.2
        have := b.1
        change i = z at a
        omega
      rw [side,endPosition side,own]
      exact ⟨rfl,by cases k <;> simp [Live.endAddr,Live.Mail.place]⟩
    · have side : facing s c k = .same := by
        unfold Live.forward at out
        rw [←facing] at out
        cases e : facing s c k with
        | same => rfl
        | touching | absent | extended => rw [e] at out; contradiction
      have own : p.home = z+1 := by
        change i = (s.Q:ℤ)+z at a
        omega
      rw [internalPosition side,viewed.position,own,Live.Mail.sweep]
      exact ⟨rfl,rfl⟩
  have target : (c.side k).here.addr = ((Drain.packet s k true p).target:ℤ) :=
    enter.2.trans (Live.Mail.target _ _ _ b).symm
  change ((true && (l || (match facing s c k with | .touching | .extended => true | _ => false))) &&
    atReceipt (c.side k).here (Live.forward s c k l f)) = true
  rw [enter.1,out]
  change decide ((c.side k).here.addr = ((Drain.packet s k true p).target:ℤ)) = true
  exact decide_eq_true target

theorem landingOnly (on : l = false) (edgeAt : i+1 = (s.Q:ℤ))
    (seen : x (i+1) = some p)
    (ok : nextReceipt s .guarded c k l f = true) : p.home = 0 := by
  subst l
  have landAt : outLane s i = true := decide_eq_true edgeAt.ge
  have out : Live.forward s c k false f = some (Drain.packet s k true p) := by
    rw [viewed.out,landAt,seen];rfl
  have moved := viewed.seam (by rw [seen];simp) p
  rw [landAt] at moved
  have side : facing s c k = .touching := by
    cases e : facing s c k with
    | touching => rfl
    | same | absent | extended => rw [e] at moved; cases moved
  change ((true && (false || (match facing s c k with | .touching | .extended => true | _ => false))) &&
    atReceipt (c.side k).here (Live.forward s c k false f)) = true at ok
  rw [side,out] at ok
  change decide ((c.side k).here.addr = ((Drain.packet s k true p).target:ℤ)) = true at ok
  have h := of_decide_eq_true ok
  rw [endPosition side,Drain.packet,Live.Mail.target _ _ _ (legalHome viewed.scope seen)] at h
  cases k <;> simp [Live.endAddr,Live.Mail.place] at h <;> omega

theorem completedHere (seen : x i = some p) (last : i = (s.Q:ℤ)+p.home) :
    oldReceipt .guarded c k l f = true := by
  have b := legalHome viewed.scope seen
  have slot := viewed.slot
  have z1 := viewed.pitch.2
  have p0 := b.1
  cases l
  · change i = z at slot
    omega
  have eq : p.home = z := by change i = (s.Q:ℤ)+z at slot;omega
  have target : c.center.here.addr = ((Drain.packet s k true p).target:ℤ) := by
    refine viewed.position.trans ?_
    rw [←eq]
    exact (Live.Mail.target _ _ _ b).symm
  unfold oldReceipt
  rw [viewed.center,seen]
  change decide (c.center.here.addr = ((Drain.packet s k true p).target:ℤ)) = true
  exact decide_eq_true target

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime



