module

public import Gacs.Paper.Time19.PressureIntent

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)

variable {g : Goal} {e : Round g}
variable {t : Time} {y : ℤ}

theorem noArms (seed : Seeded) (space : near (installed g).plan e.j.n e.x y)
    (dt : t ≤ e.stop) :
    ¬pressure (sight e.j y t) ∧ ¬extPressure (sight e.j y t) := by
  constructor
  · rintro ⟨_,⟨r,offer⟩|(w|w)⟩
    rotate_left
    rotate_left
    · obtain ⟨⟨D,pick⟩,_⟩ := w
      have core : coreGuard (installed g).plan e.j.n e.x y := by
        unfold near at space; rw [coreGuard,abs_le]; omega
      have pick' : (e.j.data y t).kind = .growth D := pick
      have germ := noMembers seed g e y core t dt (by rw [pick']; exact ⟨Kind.noConfusion,Kind.noConfusion⟩)
      exact Kind.noConfusion (pick'.symm.trans germ)
    rotate_right
    · have no := w.2
      unfold armCut at no
      push Not at no
      obtain ⟨D,_,_,pick,_,_⟩ := no
      have germ := visibleGerms seed g e y space t dt D (by rw [pick];exact ⟨Kind.noConfusion,Kind.noConfusion⟩)
      exact Kind.noConfusion (pick.symm.trans germ)
    have pick : ((sight e.j y t).side r).2.kind = .member := offer.1.1
    have germ := visibleGerms seed g e y space t dt r (by rw [pick];decide)
    exact Kind.noConfusion (pick.symm.trans germ)
  rintro ⟨_,r,v,due⟩
  have h : ((sight e.j y t).side r).2.sprout.wish (!r) = Fourteen.ext v (!r) :=
    due.1.2.2.2.1
  rcases orders seed space dt r (!r) with q|q <;> rw [q] at h <;>
    cases v <;> exact Kind.noConfusion h

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
