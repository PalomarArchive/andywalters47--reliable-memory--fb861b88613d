module

public import Gacs.Paper.Gap15.Contact
public import Gacs.Paper.Gap15.PriorDark

/-! G → 15.16. Recover the grantor's actual input when it need not have occupied that position for two full periods. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D}
    {x : ℤ} {t : Time}

def viewed (A : Scene s S D) (x : ℤ) (t : Time) :=
  ∀ v, v ≤ t → t < v+A.M.P.upper →
    tested A ⟨x,v⟩ ∧ Fourteen.guard A.M A.h x v true

/-- If a donor is live at the end of a tested upper period,
then its last switch is strictly inside that period. Either the
site remained occupied or the change to occupancy itself forces
a switch. -/
theorem recent_live (a : Ground A) (o : viewed A x t)
    (l : (A.F (A.h x t)).kind.live) (q : A.M.P.upper ≤ t) :
    ∃ v, v ≤ t ∧ t < v+A.M.P.upper ∧ switch A.h x v := by
  by_cases b : up A.M A.h x t
  · exact last_switch a.tests b (fun i h e => (o i h e).2) q
  unfold up at b
  push Not at b
  obtain ⟨i,m,n,e⟩ := b
  have c := (a.letters _ l).1
  obtain ⟨v,iv,vt,w⟩ := change_between a.regular.right m (fun h => e (h ▸ c))
  exact ⟨v,vt,n.trans_lt (add_lt_add_left iv _),w⟩

/-- Even a newly appearing live donor has a genuine old input
within two upper periods. A tested birth cannot install a live
letter directly. No assumption that the donor was a member over
this earlier interval is needed. -/
theorem recent_input (a : Ground A) (o : viewed A x t)
    (l : (A.F (A.h x t)).kind.live) (q : A.M.P.upper ≤ t) :
    ∃ i, i < t ∧ t < i+2*A.M.P.upper ∧ producedAt A x i t := by
  obtain ⟨b,f,h,y⟩ := recent_live a o l q
  have r := a.regular.right
  have z := a.regular.finite
  obtain ⟨v,d,m,e,last⟩ := latest r z x t
  have near' := h.trans_le (add_le_add_left (last b f y) _)
  have pos : 0 < v := by
    by_contra! k
    exact near'.not_ge ((add_le_add_left k _).trans (by simpa))
  obtain ⟨w,c,i,_⟩ := prior z pos m
  obtain ⟨test,guard⟩ := o _ d near'
  have live : (atCell A ⟨x,v⟩).kind.live := by rw [e] at l; exact l
  have old : A.M.L.present (A.h x w) := by
    rcases prior_live A a test live with ⟨j,_⟩|⟨x₀,d₀,h₀⟩
    · exact False.elim (pos.ne' j)
    have t' : leftValue A.h x v (A.h x w) := ⟨w,i.1,fun _ l₀ u₀ => throughout r i l₀.le u₀⟩
    rwa [left_unique t' d₀]
  obtain ⟨u,_,lag,lim,_,pr⟩ := observation a.tests r z c i old guard
  have p := A.M.P.pos
  have ut := (lt_add_of_pos_right _ (show 0 < A.M.P.lower/4 by positivity)).trans_le (lag.trans d)
  refine ⟨u,ut,?_,by unfold producedAt; rwa [e]⟩
  rw [two_mul,← add_assoc]
  exact near'.trans (add_lt_add_left lim _)

end
end Gacs.Paper.Gap15
