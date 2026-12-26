module

public import Gacs.Paper.S17.LeadBound
public import Gacs.Paper.Frontier.Letters

/-! G → §16.1. Bound terminal-age residence of a surviving nonmember by the real coupled clock, including an arbitrary initial freeze. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

open Fifteen Seventeen.Locus Control

/-- The first frozen invocation can be free. All later live
nonmember calls at the final age spend the two-phase Die timer. -/
def dueOld (v : Control.D s) :=
  if v.repair.frozen.val = 0 then Fourteen.left v.death else 266

/-- Even an arbitrary damaged timer is paid within 266 calls. -/
theorem dueOld_bounds (v : Control.D s) : 1 ≤ dueOld v ∧ dueOld v ≤ 266 := by
  have b := Fourteen.range v.death (by decide : 0 < p₁)
  have p : 2*p₁+1 < 266 := by decide
  unfold dueOld
  split <;> omega

variable {i : Ten.Input (Control.S s)} {z₀ : Control.D s}

/-- Every old nonmember reaching a live output clears the pin.
A fresh old-age stall cannot start another freeze episode. -/
theorem thaw_old (trace : Follows i z₀) (live : i.center.2.kind.live)
    (prior : i.center.2.kind ≠ .member) :
    z₀.repair.frozen.val = 0 := by
  obtain ⟨x,rfl⟩ := trace.on (trace.remains live)
  rw [put_repair]
  change (writeCore i (change i).core).val.frozen.val = 0
  simp only [writeCore,ite_eq_right prior,ite_eq_left live]
  rfl

/-- The old nonmember leaves its kind at the next Finish.
If it does not, a known terminal input stays terminal and
every unfrozen delay costs a call of Die. -/
theorem terminal_old (trace : Follows i z₀) (live : i.center.2.kind.live)
    (prior : i.center.2.kind ≠ .member)
    (last : i.center.2.repair.age.val = s.U-1)
    (survives : z₀.kind.live) (later : z₀.kind ≠ .member) :
    z₀.repair.age.val = s.U-1 ∧ dueOld z₀ < dueOld i.center.2 := by
  have write := trace.survivor live survives
  obtain ⟨no,eq⟩ := write.2.resolve_right (by
    rintro ⟨_,_,c⟩
    apply later
    rw [trace.kind,c]
    rfl)
  have atEnd : atCut i := last
  have thawed := thaw_old trace live prior
  constructor
  · have a := congrArg Head.age (trace.head survives.1)
    rw [eq] at a
    rw [a]
    change (ageOut i).val = s.U-1
    unfold ageOut
    rw [ite_eq_right (fun k => prior k.1),movement,marchStep_eq]
    have frozen := Thirteen.stationary (cells i) i.center.2.marchWait (.inr last)
    change (march (cells i) i.center.2.marchWait).1.age.val = _
    rw [frozen]
    exact last
  rw [dueOld,ite_eq_left thawed,dueOld]
  split
  · rename_i free
    have costs : charged i := by
      by_contra stop
      have pressureOff : ¬pressure i := fun h => stop (Or.inl h)
      have notChan : ¬channel i.center.2.kind := fun h =>
        stop (.inr (.inr (.inr (.inr (.inr (.inl ⟨h,.inl atEnd⟩))))))
      exact no ⟨atEnd,pressureOff,notChan,.inl free,fun m => (prior m).elim,
        fun m => (prior m).elim,fun m => (prior m).elim⟩
    have debt := Fourteen.drops _ (by decide : 0 < p₁) (trace.countdown live survives costs)
    omega
  have cap := Fourteen.range z₀.death (by decide : 0 < p₁)
  have p : 2*p₁+1 < 266 := by decide
  omega

end
end Gacs.Paper.Frontier
