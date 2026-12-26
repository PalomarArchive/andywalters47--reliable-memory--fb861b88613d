module

public import Gacs.Paper.S17.FenceRoute

/-! §17.2. Pass the protected exterior through actual stored wishes. -/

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
open Gap15 (near viewed belonging loadAt)
open Locus
variable {j : Bool} {n m K : ℕ} {o : ℤ} {u v c : Time} {I : Set ℤ}
namespace Fence
variable (w : Fence f I o K a c b)
include w

/-- The stored wish itself reaches back to an eligible high
depth. A member capable of issuing it cannot have the wrong
name, either on an exterior base or inside the opening. -/
theorem issuer_at (gate : pass A I o K a c b) (loc : x ∈ I)
    (enough : c+44*A.M.P.upper ≤ t) (end' : t ≤ b)
    (mem : (atCell A ⟨near A x j,t⟩).kind = .member)
    (send : (A.F (A.h (near A x j) t)).wish (!j) = .member) :
    Fifteen.baseAt A ⟨near A x j,t⟩ = o := by
  have ct : c ≤ t := le_self_add.trans enough
  have y : (atCell A ⟨near A x j,t⟩).kind.live := by rw [mem];trivial
  have now := w.observe_next loc j ⟨ct,end'⟩
  have day := le_add_self.trans (w.warm.le.trans ct)
  have head₀ := w.toScan.head_ok now day y
  by_contra fail
  have wrong : stray A o (near A x j) t :=
    ⟨y,fun no => fail ((((placed _ _ head₀).1 mem).symm).trans no)⟩
  by_cases inside : near A x j ∈ I
  · obtain ⟨v,before,early,read,_⟩ := reads_back w.ground now y day
    obtain ⟨valid,measure⟩ := (priority _ _).mp (w.strict.write _ _ _ read mem send)
    have parent := valid.2.1
    change (f.repair (A.h (near A x j) v)).toActor.kind = .member at parent
    rw [f.actor] at parent
    have prev : (atCell A ⟨near A x j,v⟩).kind.live := by
      change (A.F (A.h (near A x j) v)).kind.live
      rw [parent]; trivial
    have idx := (w.toScan.retain y prev (n:=0) (.inl mem) read).1
    have bad : stray A o (near A x j) v :=
      ⟨prev,by unfold Twelve.colony; rw [idx];exact wrong.2⟩
    change delta < ((f.repair (A.h (near A x j) v)).toActor.depth (!(!j))).val at measure
    rw [f.actor,Bool.not_not] at measure
    rw [show c+44*A.M.P.upper=c+42*A.M.P.upper+2*A.M.P.upper by ring] at enough
    exact measure.not_ge (w.capped gate inside (le_of_add_le_add_right (enough.trans early.le))
      (before.le.trans end') bad parent j)
  exact w.outside gate (neighbor_charged f w.room' loc j t) inside ct end' wrong (.inl mem)
end Fence

end
end Gacs.Paper.Seventeen
