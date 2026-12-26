module

public import Gacs.Paper.Gap15.ClockOriginFinal

/-! G · §16.4 → §§19–20. Process uses the local ballot. The maintained operand has a successful §13.2 donor when changed. The actual head may also clear at member age zero. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

open Fifteen Gap15

namespace Ballot
variable {j} {i : ℕ} {d : Bool}

open Control

theorem latch {input : Ten.Input (Control.S s)} {out : Control.D s}
    (f : Control.Follows input out) (member : input.center.2.kind = .member)
    (kept : out.kind = .member) (safe : (cells input).center.age.val < s.U-1) :
    out.core.val.doomed =
      if (cells input).center.age.val = s.process then input.center.2.result.doomed
      else headDoom input := by
  have live : input.center.2.kind.live := by rw [member];trivial
  have next : out.kind.live := by rw [kept];trivial
  have ne : ¬ending input := fun x => safe.ne x.1
  have eq := f.head next.1
  rw [((f.survivor live next).2.resolve_right (fun n => ne n.1)).2] at eq
  have change : out.core.val.doomed =
      if Control.decision input then input.center.2.result.doomed else headDoom input :=
    congrArg Head.doomed eq
  have notCut : ¬atCut input := safe.ne
  simpa only [Control.decision,notCut,not_false_eq_true,member,and_self,and_true] using change

theorem donor {input : Ten.Input (Control.S s)}
    (h : keepDoom input ≠ (cells input).center.doomed) :
    doomPhase s (cells input).center.age.val ∧
    ∃ side, grantsBit input doomTrack side ∧
      ((input.side side).2.core.val.doomed) = keepDoom input := by
  unfold keepDoom at h ⊢
  split
  · rename_i ready
    rw [ite_eq_left ready] at h
    refine ⟨ready,?_⟩
    unfold fieldBit at h ⊢
    split
    · exact ⟨false,by assumption,rfl⟩
    · split
      · exact ⟨true,by assumption,rfl⟩
      · exact False.elim (h (by split_ifs; rfl))
  · rename_i off
    exact False.elim (h (ite_eq_right off))

end Ballot
end Stage

end
end Gacs.Paper.Frontier
