module

public import Gacs.Paper.Time19.Orders

/-! The bottom opening charges no later than date 5. The
adaptive race cannot start before 9 upper dwells. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Lift21
open scoped Classical Control
noncomputable section

variable {p : Design} {n : ℕ} {x : ℤ} {w : Sample p.base}
    {i l : ℕ} {j k : Fin 4} {r s : Request}

theorem Order.before (a : Order p n x w i j r) (b : Order p n x w l k s)
    (lt : i < l) : anchorTime r + 3*H p.plan n ≤ anchorTime s := by
  unfold Order at a b
  rw [ite_eq_right (by omega : ¬(n = 0 ∧ l = 0))] at b
  obtain ⟨v,t,g,rfl⟩ := b
  split at a
  · rename_i h
    have k₀ := h.1
    subst n
    rw [a.2]
    refine le_trans ?_ g.past
    refine le_trans ?_ le_add_self
    norm_num [opening,anchorTime,H,Eleven.upper]
  obtain ⟨_,_,u,rfl⟩ := a
  exact u.later g lt

theorem Order.apart (a : Order p n x w i j r) (b : Order p n x w l k s)
    (ne : i ≠ l) : Disjoint (exposure p.plan n r) (exposure p.plan n s) := by
  rcases lt_or_gt_of_ne ne with t|t
  · exact apartTime (a.before b t)
  exact Disjoint.symm (apartTime (b.before a t))

theorem Order.narrow (a : Order p n x w i j r) (b : Order p n x w l k s)
    (ne : i ≠ l ∨ j ≠ k) : separate p.plan n r s := by
  by_cases h : i = l
  · subst l
    have e := ne.resolve_left (not_not.mpr rfl)
    unfold Order at a b
    split at a
    · rename_i h
      rw [ite_eq_left h] at b
      rw [a.2,b.2,h.1]
      apply apartLane
      change (B p.plan.R 0:ℤ) ≤ |x+j.val-(x+k.val)|
      rw [B,le_abs]
      omega
    rename_i h
    rw [ite_eq_right h] at b
    obtain ⟨_,_,u,rfl⟩ := a
    obtain ⟨_,_,v,rfl⟩ := b
    exact u.narrow v e
  exact apartSmall (a.apart b h)

end
end Gacs.Paper.Frontier.Time19.Chase
