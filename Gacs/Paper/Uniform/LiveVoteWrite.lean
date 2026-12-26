module

public import Gacs.Paper.Uniform.LiveSame23
public import Gacs.Paper.Uniform.LiveOutside
public import Gacs.Paper.Uniform.LiveVoteDest

/-! §19.5. A result request is a hard local transfer
from the next Cpt tape, with both visibility checks intact.
Unrelated operations leave that vote bit untouched. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access
open scoped Classical
noncomputable section

open Seventeen Desk Desk.Wave
open scoped Template.Eval


variable (r : Fin 3)

theorem low_private : sharedSlot (dest r) = false ∧ Ribbon.stored (dest r) = true := by
  fin_cases r <;> decide

variable (i : Ten.Input View) (o : Orders) (shown : Bool → Bool)

def driven (n : Option Need) :=
  weave i (visible (narrowRow o ((n.map wires).getD {}) n) shown) (dest r)

private theorem asleep :
    driven r i o shown none = i.center.old.narrow (dest r) := by
  obtain ⟨a,b⟩ := low_private r
  simp [driven,weave,visible,merge,narrowRow,mirror,a,b,actBit,screen]

private theorem spare (a : Need) (miss : pin a.output ≠ dest r) :
    driven r i o shown (some a) = i.center.old.narrow (dest r) := by
  obtain ⟨k,b⟩ := low_private r
  have c : scalarJob a (wires a).narrow = {} ∨
      scalarJob a (wires a).narrow = (wires a).narrow := by
    unfold scalarJob; split <;> simp
  unfold driven narrowRow
  simp only [Option.map_some,Option.getD_some]
  rcases c with c|c <;> rw [c]
  · simp [weave,visible,merge,mirror,k,b,actBit,screen]
  by_cases y : a.scope.number = 6
  · have lo : dest r ≠ relay := by unfold dest relay Slot.vote Slot.work; omega
    have hi : dest r ≠ randOut := by unfold dest randOut drawSlot Slot.vote Slot.work; omega
    simp [weave,visible,merge,mirror,wires,y,broadcast,Orders.act,k,b,actBit,screen,lo,hi]
  simp [weave,visible,merge,mirror,wires,direct,y,Orders.act,k,b,actBit,screen,Ne.symm miss]

private theorem copied (s : Level) (j : ℤ) (t : ℕ) (h : shown true = true) :
    driven r i o shown (some ⟨s,j,t,.result,false,.cpt,whole (Slot.vote r.val)⟩) =
      (i.side true).bit := by
  have b := (low_private r).2
  let a : Need := ⟨s,j,t,.result,false,.cpt,whole (Slot.vote r.val)⟩
  have eq : scalarJob a (wires a).narrow =
      ({} : Orders).act (dest r) (.copy (some true,128)) := rfl
  change driven r i o shown (some a) = _
  simp only [driven,narrowRow,Option.map_some,Option.getD_some,eq]
  have read : lines (i.side true) 128 = (i.side true).bit := rfl
  simp [weave,visible,merge,Orders.act,b,screen,copyShown,absent,h,actBit,atSide,read,mirror]

theorem drives (advance : Bool) (s : Level) (cfg : Config) (b : i.center.head.member = true)
    (late : s.compute ≤ i.center.head.age)
    (e : i.center.head.age < s.process) (live : (i.side true).head.live = true) :
    let q := (visit s cfg i.center).compute (clock s i.center.head.age)
    (issueWith wires s cfg i false advance).mail.narrow (dest r) =
      if hits r q then (i.side true).bit else i.center.old.narrow (dest r) := by
  intro q
  have u : (visit s cfg i.center).issue cfg.upperUtility i.center.head i.center.old.votes.order = q := by
    rw [Visit.issue,ite_eq_right (fun j => e.not_ge j.1),ite_eq_left b]
    rfl
  change (⟨s,i.center.head.addr,cfg.setup⟩ : Visit).issue cfg.upperUtility i.center.head i.center.old.votes.order = q at u
  rw [Gacs.Paper.Uniform.Live.Deck23.issue_late _ _ _ _ _ _ _ late]
  change weave _ (visible (Protection.route _ _ _ _ _ (narrowRow _ _ _)) _) _ = _
  simp only [Protection.before e]
  simp only [u]
  by_cases h : hits r q
  · rw [ite_eq_left h]
    have k := (onlyResult _ r _ h).2.2.2
    rw [k]
    exact copied r i _ (fun j => (i.side j).head.live) _ _ _ live
  rw [ite_eq_right h]
  cases k : q.pending with
  | none => exact asleep r i _ _
  | some a => exact spare r i _ _ a (fun m => h ⟨a,k,m⟩)


end
end Gacs.Paper.Uniform.Live.Systematic

