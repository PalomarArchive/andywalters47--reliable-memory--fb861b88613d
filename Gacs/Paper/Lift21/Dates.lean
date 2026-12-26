module

public import Gacs.Paper.Lift21.Guard

/-! D → 21.11. Derive the charging dates for a start-age reservation from the actual occupied switches and local damage guard. -/

@[expose] public section

namespace Gacs.Paper.Lift21

open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section

variable {S D : Type} {M : Ten.Rob S D} {h : History ℤ S}
    {y : ℤ} {a p q t : Time}

/-- A single wide clear rectangle bounds each of three successive
dwells, including the one producing the retained output. -/
theorem bounded_next (d : Fourteen.passed M h) (e : Ten.clear M.L M.B M.P.upper h y a true)
    (z : a ≤ p) (l : p ≤ a+2*M.P.upper) (w : M.L.present (h y p))
    (r : Seven.nextSwitch h y p q) : q ≤ p+M.P.upper := by
  have pos := M.P.pos.trans_le M.P.ordered
  have k : p+M.P.upper ≤ a+3*M.P.upper := by
    rw [show a+3*M.P.upper = a+2*M.P.upper+M.P.upper by ring]
    exact add_le_add_left l _
  have j : a < p+2*M.P.upper := z.trans_lt (lt_add_of_pos_right _ (by positivity))
  by_contra! b
  apply d y a .trans (by simp) e
  apply Ten.long_central
  refine ⟨p,p+M.P.upper,z,⟨j,le_self_add.trans k⟩,⟨?_,k⟩,w,le_rfl,?_⟩
  · exact j.trans_le (add_le_add_left le_self_add _)
  · rintro ⟨v,hv,ev,x⟩
    exact (ev.trans_lt b).not_ge (r.2.2 _ hv x)

/-- Two occupied updates following a positive reservation date
give the exact pair charged by 10.16. If the sampled letter is
also present, the retaining update is within the same window. -/
theorem dated_pair (d : Fourteen.passed M h) (e : Ten.clear M.L M.B M.P.upper h y a true)
    (z : 0 < a) (b : M.L.present (h y a)) (r : Seven.nextSwitch h y a p)
    (f : M.L.present (h y p)) (v : Seven.nextSwitch h y p q)
    (o : M.L.present (h y q)) (s : Seven.nextSwitch h y q t) :
    Ten.dates12 M.L M.P h y a p q ∧ t ≤ a+3*M.P.upper := by
  have g := bounded_next d e le_rfl le_self_add b r
  have k : p ≤ a+2*M.P.upper := by rw [two_mul,←add_assoc]; exact g.trans le_self_add
  have u := bounded_next d e r.1.le k f v
  have m : q ≤ a+2*M.P.upper := by
    rw [two_mul,←add_assoc]
    exact u.trans (add_le_add_left g _)
  have n := bounded_next d e (r.1.trans v.1).le m o s
  refine ⟨⟨by simp [z.ne',r],f,v,m⟩,?_⟩
  rw [show a+3*M.P.upper = a+2*M.P.upper+M.P.upper by ring]
  exact n.trans (add_le_add_left m _)

end
end Gacs.Paper.Lift21
