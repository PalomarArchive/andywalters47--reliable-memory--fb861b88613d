module

public import Gacs.Paper.S17.FenceWalk
public import Gacs.Paper.S17.PriceAnimation

/-! §17.2. Charge an actual issuing read to an earlier exterior seat, preserving its name through the stored request. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground)
open Gap15 (Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t b : Time}
    {r : Rims s} {f : Gap15.Fields A} {z : Issuer s A.M} {p : Portal s A.M}

open Fifteen (atCell)
open Gap15 (near viewed producedAt)
variable {j : Bool} {n m : ℕ} {o : ℤ} {u : Time} {I : Set ℤ}
namespace Scan
variable (w : Scan f I a b)
include w

/-- A post-warm wrong member inside the opening cannot even
announce outward unless the previous depth chain crossed the
far side into an earlier old occupant. -/
theorem wish_out (loc : x ∈ I) (start : a+A.M.P.upper ≤ u) (stop : t ≤ b)
    (enough : u+44*A.M.P.upper ≤ t)
    (checks : ∀ y ∈ I, ∀ j, ∀ v ∈ Set.Icc u t, viewed A (near A y j) v)
    (guard : cleanCuts A I o a b)
    (wrong : stray A o x t) (mem : (atCell A ⟨x,t⟩).kind = .member)
    (send : (A.F (A.h x t)).wish (!j) = .member) :
    outerRead A I o j u t 42 := by
  have begin₀ : a+A.M.P.upper ≤ t := start.trans (le_self_add.trans enough)
  obtain ⟨v,before,early,read,_⟩ := reads_back w.ground
    (w.surveyed loc begin₀ stop) wrong.1 (le_add_self.trans begin₀)
  obtain ⟨valid,measure⟩ := (priority _ _).mp (w.strict.write _ _ _ read mem send)
  have parent := valid.2.1
  change (f.repair (A.h x v)).toActor.kind = .member at parent
  rw [f.actor] at parent
  have now : (atCell A ⟨x,v⟩).kind.live := by
    change (A.F (A.h x v)).kind.live
    rw [parent]; trivial
  have idx := (w.retain wrong.1 now (n:=0) (.inl mem) read).1
  have bad : stray A o x v := ⟨now,by unfold Twelve.colony; rw [idx];exact wrong.2⟩
  change delta < ((f.repair (A.h x v)).toActor.depth (!(!j))).val at measure
  rw [f.actor,Bool.not_not] at measure
  rw [show u+44*A.M.P.upper=u+42*A.M.P.upper+2*A.M.P.upper by ring] at enough
  obtain ⟨y,inside,out,z,time,bad',old⟩ := w.depth_out guard loc start
    (before.le.trans stop) (le_of_add_le_add_right (enough.trans early.le))
    (fun y k z r h => checks y k z r ⟨h.1,h.2.trans before.le⟩) bad parent measure
  exact ⟨y,inside,out,z,⟨time.1,time.2.trans before.le⟩,bad',old⟩
end Scan

end
end Gacs.Paper.Seventeen
