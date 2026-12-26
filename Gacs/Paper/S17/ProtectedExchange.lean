module

public import Gacs.Paper.S17.NarrowBridge

/-! G → F. Exact remaining overlap obligation with the two actual alternatives and no demand on translated histories outside the guard. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

open Seventeen.Locus

/-- Recovery if the two accepted stamps require a later
candidate at the first origin by the common observation. -/
def released (e : Overlap r h) :=
  ∃ z, e.old < z ∧ z ≤ e.now ∧ candidate r h e.left z

namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d)

/-- The one-dimensional handover read by §19.5. The full
strips and the short initial history remain separate. An
unmarked lower core at a later date needs only the actual
single-edge obstruction and its price near the period cut. -/
theorem handover_split (f : Gap15.funded j.s) {m : ℕ}
    (g : j.PaidInterior m) (c : j.CutPrice m)
    (wide : ∀ e : Overlap j.r j.h, widePast j.s j.L j.h e.left e.old →
      widePast j.s j.L j.h e.other e.later → released e)
    (early : ∀ (e : Overlap j.r j.h) x a, e.directCore x a →
      Ten.clear j.L.L j.s.next.B j.s.next.high j.h x a false →
      (e.old < 4*j.s.high ∨ narrowOverlap j.s e.left e.other) →
      e.old < 2*j.s.high+spanCost j.s 9999997 → released e) :
    handover j.r j.h := by
  intro x y xy close v t a l b w h h' u u' i i' watch
  let e : Overlap j.r j.h := ⟨x,y,v,t,a,xy,close,l,b,w,h,h',u,u',i,i',watch⟩
  rcases j.cases_guarded f e with ⟨left,right⟩|⟨z,k,core,dry,edge⟩
  · exact wide e left right
  rcases lt_or_ge e.old (2*j.s.high+spanCost j.s 9999997) with t|t
  · exact early e _ _ core dry edge t
  exact (j.direct f g c e core dry t).elim

/-- Projection of Lemma 16.3 at a single disputed position
suffices for both full strips. This version need not assert
anything about the narrow or clipped hypotheses. -/
theorem released_of_support (e : Overlap j.r j.h)
    (old : widePast j.s j.L j.h e.left e.old)
    (later : widePast j.s j.L j.h e.other e.later)
    (w : ∀ x v i, candidate j.r j.h x v → j.U.L.present (fromRow j.r j.h x v) →
      i < j.s.Q → widePast j.s j.L j.h x v → supported j.s v (atIndex j.r j.h x i)) :
    released e := by
  obtain ⟨i,l,k,q,near⟩ := crossing_pair e.apart e.distance
  obtain ⟨_,p,m⟩ := shared_date
    (w _ _ _ e.earlierRow e.read l old)
    (w _ _ _ e.otherRow e.readOther q later)
    e.order.le (e.before.trans_lt e.recent)
  exact (clash j.ok.1.1 e.apart near p m).elim

end Stage

end
end Gacs.Paper.Frontier
