module

public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Uniform.LiveParityScalar
public import Gacs.Paper.Uniform.LiveQuietBase

/-! §§18.1,19.1. During encoding the mailbox movement
uses only the link boxes. In particular an idle codec leaves
the check and input registers alone, on both physical buses. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}

open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open scoped Classical Template.Eval
namespace Pulse.BusRun
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {D : Seed s}
    {x : ℤ} {z : ℕ} {y : Wave.Triple s}

theorem link (s : Level) (I : Ten.Input Card) (u : own k) :
    clearAt (Gacs.Paper.Uniform.Live.Deck23.lanesOf s I {}) k := by
  refine ⟨(Gacs.Paper.Uniform.Live.Deck23.mailOnly _ _).1,?_⟩
  let j := k / 2
  let b := decide (k%2 = 1)
  have d : ∀ l r f, j ≠ track l r f := by
    intro l r f
    have e : track l r f < 40 := by cases l <;> cases r <;> cases f <;> decide
    have c : 32 ≤ track l r f := by cases l <;> cases r <;> cases f <;> decide
    unfold own at u
    unfold j;omega
  have n : Slot.box j b = k := by
    unfold Slot.box b j
    by_cases e : k%2=1
    · rw [decide_eq_true e,Bool.toNat_true];omega
    rw [decide_eq_false e,Bool.toNat_false];omega
  have z : Mail.code (Gacs.Paper.Uniform.Live.Deck23.lanesOf s I {}) j b = Mail.idle := by
    simp only [Gacs.Paper.Uniform.Live.Deck23.lanesOf,List.foldl,Mail.changed,ite_eq_right (d _ _ _)]
    rfl
  unfold Mail.code at z
  rw [n] at z
  exact Prod.mk.inj z

theorem clearAt.mirror {o : Orders} (h : clearAt o k) : clearAt (Live.mirror o) k := by
  simp [clearAt,Live.mirror,h.2.1,h.2.2]

theorem clearAt.row {o w : Orders} (h : clearAt o k) (m : w.move k = none) :
    (Live.merge o w).put = none ∧ (Live.merge o w).move k = none ∧
      (Live.merge o w).action k = w.action k := by
  cases e : w.action k <;> simp only [Live.merge,e,m,h.1,h.2.1,h.2.2,and_self]

theorem visible_on (o : Orders) (f : Bool → Bool) (a : ∀ j, f j = true) :
    visible o f = o := by
  have unit (r : Ref) : absent f r = false := by unfold absent;cases r.1 <;> simp [a]
  have direct (b : Act) : screen f b = b := by
    cases b <;> simp [screen,copyShown,andShown,unit]
  have l : (fun i => (o.move i).filter (fun q => f q.1)) = o.move := by
    funext i; cases e : o.move i <;> simp [a]
  have r : (fun i => if (o.move i).any (fun q => !f q.1) then Act.fill false
      else screen f (o.action i)) = o.action := by
    funext i; cases e : o.move i <;> simp [a,direct]
  exact congrArg₂ (fun g h => Orders.mk o.put o.get g h) l r

theorem shown (cl : Turn.rowAt D.paint (Turn.Powered.controls (D.line v t)) t)
    (x i : ℤ) : ∀ j, Access.sees (D.site v x t i).blur j = true := by
  intro k
  change ((D.oldInput v x t i).side k).head.live = true
  rw [LocalCopy.peerHead cl]
  change decide ((D.site v x t (i+sign k)).data.center.2.1.kind.live) = true
  rw [Seed.member cl]
  decide


end Pulse.BusRun

end
end Gacs.Paper.Uniform.Live.Parity

