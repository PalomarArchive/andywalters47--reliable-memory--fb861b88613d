module

public import Gacs.Paper.Gap15.FirstGerm
public import Gacs.Paper.Frontier.Trail

/-! G → F. Walk the physical observation cone back to the homogeneous row, at one pitch per quarter lower dwell. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {i k : ℕ}

namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d) {o o' : ℤ} {dir dir' : Bool} {c : Time}

/-- Include earlier pending reads. Even if successive sites are at
different phases, each actual read costs at least one quarter of L. -/
theorem first_cone (init : j.startBirth) {n : ℕ} (room : n < j.s.U)
    (early : t ≤ (n:Time)*(j.M.P.lower/4))
    (clear : ∀ y, |y-x| ≤ (n:ℤ)*j.M.B → ∀ v ≤ t, Fourteen.guard j.M j.h y v true) :
    FirstGerm n (j.data x t) := by
  induction n generalizing x t with
  | zero =>
    have eq : t = 0 := le_antisymm (by simpa using early) zero_le
    subst t
    intro l
    exact False.elim (l.2 (dormant_zero ((p.present j.n _).mpr l.1)).1)
  | succ n ih =>
    have reg : Regular j.M.L.vacancy j.M.B j.h := j.ground.regular
    obtain ⟨v,vt,tick,eq,_⟩ := latest reg.right reg.finite x t
    have same : j.data x t = j.data x v := congrArg (fun w => (j.cell w).2) eq
    rw [same]
    intro live
    have guard := clear x (by simp) v vt
    have on : j.present x v := (p.present j.n _).mpr live.1
    obtain ⟨b,stamp,next,pre,_,_⟩ := trace_old init guard tick on (fun h => live.2 h.1)
    obtain ⟨u,_,lag,_,old,call⟩ :=
      observation j.ok.2 reg.right reg.finite stamp next pre guard
    change j.h x u = j.h x b at old
    have p₀ : j.present x u := by unfold present at *; rwa [old]
    have act : Control.Follows (j.inputAt x u) (j.data x v) := j.physical _ _ _ call
    have prior : u ≤ (n:Time)*(j.M.P.lower/4) := by
      rw [Nat.cast_succ,add_mul,one_mul] at early
      exact le_of_add_le_add_right (lag.trans (vt.trans early))
    have earlier (z : ℤ) (near : |z-x| ≤ (j.M.B:ℤ)) : FirstGerm n (j.data z u) := by
      refine ih (by omega) prior ?_
      intro w dist r h
      apply clear w _ r (h.trans (le_self_add.trans (lag.trans vt)))
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (abs_sub_le w z x).trans (add_le_add dist near)
    refine first_step act ((p.present j.n _).mp p₀) (earlier x (by simp)) ?_ room live
    intro i adj
    rw [(nearby adj).2]
    exact earlier _ (stepLength (j:=j) (x:=x) (l:=i)).le

end Stage

end
end Gacs.Paper.Frontier
