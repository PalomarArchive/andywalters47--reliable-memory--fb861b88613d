module

public import Gacs.Paper.Time19.PressureTapCost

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
variable {c : ℤ} {i k : Address e.j.s} {b q t u : Time} {r : Bool}

theorem twoTaps (seed : Seeded) : ∀ g (e : Round g) c, ∀ t ≤ e.stop, steady e c t →
    ∀ i : Address e.j.s, i.val = center e.j.s → ∀ a b, triple e c i a b t →
      ∃ u ≤ t, tap e c i u ∧ datedAge e c i a ≤ datedAge e c i u ∧
        datedAge e c i a + e.j.s.plan.R * sizeAt e c i u ≤ datedAge e c i t := by
  intro g e c t cap clear i mid a b h
  have bt := h.last.le
  have caseB := clear.earlier bt
  obtain ⟨u,ub,first,after,spent⟩ := tapRead seed (bt.trans cap) caseB mid h.ab.le h.first h.start
  obtain ⟨v,vt,last,past,_⟩ := tapRead seed cap clear mid bt h.mid h.finish
  have used : cooling (datedAge e c i u) (col e.j c i.val u).core.val.stageEnd.val
      (col e.j c i.val v) := by
    rcases past with late|same
    · exact coolThrough seed (vt.trans cap) (clear.earlier vt) h.mid late spent
    have eq : col e.j c i.val v = col e.j c i.val b := by
      unfold col Stage.data
      rw [same]
    rw [eq];exact spent
  have bound : (col e.j c i.val u).core.val.stageEnd.val ≤ datedAge e c i v := by
    by_contra! early
    obtain ⟨start,_,_,clock⟩ := used.2 early
    obtain ⟨_,low⟩ := clock ((congrArg Fin.val last.2.1).trans start)
    rw [last.2.2] at low
    exact (by decide : ¬p₁-3 ≤ 128) low
  rw [first.length seed (ub.trans (bt.trans cap)) (caseB.earlier ub)] at bound
  have old : datedAge e c i a ≤ datedAge e c i u := by
    rcases after with au|same
    · exact agesForward seed (ub.trans (bt.trans cap)) (caseB.earlier ub) h.first au
    exact (datedAge.eq same).ge
  exact ⟨u,ub.trans bt,first,old,(Nat.add_le_add_right old _).trans
    (bound.trans (agesForward seed cap clear last.1 vt))⟩

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
