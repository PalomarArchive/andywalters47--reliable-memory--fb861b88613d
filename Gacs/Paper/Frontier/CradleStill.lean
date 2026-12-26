module

public import Gacs.Paper.Frontier.CradleHoldGoal

/-! No dormant erasure is possible when every order is latent. Nonadjacent active transmitters are included. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {s : Level} {S D : Type} {A : Scene s S D}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ} {j : Bool}
open SelfOrg Control FirstHue
open scoped Control
variable {p : Design} {δ : ℝ} {r : Stage p δ} {k : ℕ}

theorem noBids {I : Ten.Input (Control.S s)} {d : Control.D s}
    (m : Follows I d) (on : I.center.2.kind ≠ .vac)
    (h : ∀ b, (I.side b).2.repair.wish (!b) = .latent) : d.kind ≠ .vac := by
  by_cases lat : I.center.2.kind = .latent
  swap
  · exact m.remains ⟨on,lat⟩
  have no (b : Bool) : ¬Seventeen.offer (read I) b := fun q =>
    Kind.noConfusion ((h b).symm.trans q.2.1)
  have ext (b g : Bool) : ¬extRequest I b g := by
    intro q
    have e : Kind.latent = Fourteen.ext g (!b) := (h b).symm.trans q.2.2.2.1
    cases g <;> contradiction
  have veto (b g : Bool) : ¬dueExt I b g := fun q => ext b g q.1
  have order (b : Bool) : ¬gOrder I b := fun q =>
    Kind.noConfusion ((h b).symm.trans q.2.1)
  have start : prefer I = germStart I := by
    rw [prefer,dite_eq_right (no false),dite_eq_right (no true),
      other_quiet I ext,plainOther]
    simp only [veto,order,ext,ite_false,false_and,and_false,exists_false]
  have v : (germStart I).kind ≠ .vac := by exact Kind.noConfusion
  rw [m.kind,change,ite_eq_right on,ite_eq_left lat,dormant,start,ite_eq_right v]
  exact v

theorem stillCall (big : 2*SelfOrg.cost ≤ p.plan.R)
    (calm : Still r x t) (earlier : u ≤ t) (on : r.present x u)
    (step : Follows (r.inputAt x u) (r.data x v)) :
    r.present x v ∧ r.hue (r.h x v) = r.hue (r.h x u) := by
  have deny (b : Bool) : ((r.inputAt x u).side b).2.repair.wish (!b) = .latent := by
    by_cases live : ((r.inputAt x u).side b).2.kind.live
    · obtain ⟨z,seen,diff,eq,_⟩ := Traverse.sender live
      have near : |z-x| ≤ 2*(r.M.B:ℤ) := by
        rw [abs_le]
        cases b <;> simp [Ten.nearSide] at diff <;> omega
      rw [eq] at live ⊢
      exact (calm.2 z near u earlier seen live).2.2.2 _
    rw [step.clean b live]
    rfl
  have old := (p.present _ _).mp on
  have new := noBids step old deny
  exact ⟨(p.present _ _).mpr new,(updateQuiet big le_rfl
    (calm.2 x (by simp) u earlier on) old step new (fun b _ => deny b)).2⟩

end
end Gacs.Paper.Frontier.Cradle.Splice

