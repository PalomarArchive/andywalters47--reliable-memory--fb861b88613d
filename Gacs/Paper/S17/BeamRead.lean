module

public import Gacs.Paper.S17.PairedCall

/-! §16.4 → §20.2. A physical switch in the interior reads the actual paired members on both sides. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} (j : Stage p d)

/-- Before an attempted first death, both neighboring
ports still carry actual members. At least one upper dwell
of such readings excludes every pending death but Finish. -/
theorem survives_between (warm : a+j.M.P.upper ≤ t)
    (live : ∀ w ∈ Set.Ico a t, member j.A x w)
    (early : ∀ w ∈ Set.Ico a t, (j.A.F (j.h x w)).age.val < j.s.U-1)
    (nearby : ∀ r w, w ∈ Set.Ico a t →
      member j.A (near j.A x r) w ∧ neighborsAt j.A x r w)
    (clean : ∀ w ∈ Set.Icc a t, guard j.M j.h x w true) :
    member j.A x t := by
  have base := j.M.P.pos
  have pos := base.trans_le j.M.P.ordered
  have first := (lt_add_of_pos_right a pos).trans_le warm
  by_cases prev : switch j.h x t
  case neg =>
    by_contra present
    obtain ⟨b,ab,bt,sw,absent,_⟩ := firstExit (x:=x) (P:=fun k => (j.A.F k).kind = .member)
      j.ground.regular.right j.ground.regular.finite first.le (live a ⟨le_rfl,first⟩) present
    have eq := le_antisymm bt (le_of_not_gt fun n => absent (live b ⟨ab.le,n⟩))
    exact prev (eq ▸ sw)
  obtain ⟨u,sw,step,_⟩ := Thirteen.prior j.ground.regular.finite (zero_le.trans_lt first) prev
  have earlyMember : member j.A x u := by
    rcases le_total a u with h|h
    · exact live _ ⟨h,step.1⟩
    have y := live a ⟨le_rfl,first⟩
    unfold member at y ⊢
    rw [throughout j.ground.regular.right step h first] at y
    exact y
  have active : (j.A.F (j.h x u)).kind.live := by rw [show (j.A.F (j.h x u)).kind = .member from earlyMember]; trivial
  have occ := (j.ground.letters _ active).1
  obtain ⟨v,_,lag,time,_,read⟩ := Fourteen.observation j.ground.tests j.ground.regular.right
    j.ground.regular.finite sw step occ (clean t ⟨first.le,le_rfl⟩)
  have weak : v ∈ Set.Ico a t :=
    ⟨(lt_of_add_lt_add_right (warm.trans_lt time)).le,
      (lt_add_of_pos_right _ (by positivity : 0 < j.M.P.lower/4)).trans_le lag⟩
  let i := j.take (ports j.M.L (Ten.neighborhood j.M.L j.M.B (atTime j.h v) x))
  have see (r : Bool) : i.adjacent r ∧ i.side r = j.cell (j.h (near j.A x r) v) :=
    j.contact_on (nearby r v weak).2.2.2.2.1 (live v weak) (nearby r v weak).1 (clean v ⟨weak.1,weak.2.le⟩)
  refine paired_survives (j.physical (atTime j.h v) x _ read) (live v weak) ?_ ?_ (early v weak)
  · intro r
    refine ⟨(see r).1,?_⟩
    change siblings _ ((Control.actor (i.side r)).toCell) r
    rw [(see r).2]
    exact (nearby r v weak).2
  intro r
  change (i.side r).2.kind = _
  rw [(see r).2]
  exact (nearby r v weak).1

end Stage

end
end Gacs.Paper.Frontier
