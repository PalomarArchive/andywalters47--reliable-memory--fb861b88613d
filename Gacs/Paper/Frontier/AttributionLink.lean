module

public import Gacs.Paper.S20.AttributionStored
public import Gacs.Paper.Frontier.ColorRoute

/-! §20.6, the backward color path on the physical history.
One lower read or one arm birth followed through its actual issuer.
No assumption of lower control. Isolated emergence stays explicit. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.Attribution
open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} (j : Stage p d)

structure Copy (z : ℤ) (u : Time) (y : ℤ) (v : Time) : Prop where
  old : j.present z u
  earlier : u < v
  distance : |z-y| ≤ (j.M.B:ℤ)
  hue : j.pigment z u = j.pigment y v

inductive Segment (z : ℤ) (u : Time) (y : ℤ) (v : Time) : Prop
  | one (first : Copy j z u y v)
  | arm {l : ℤ} {r : Time} (first : Copy j z u l r) (last : Copy j l r y v)

def root (x : ℤ) (a : ℕ) (y : ℤ) (v : Time) :=
  Lineage p.orbit j.w j.n x a y v (visible p.qread j.w j.n y v)

variable {j} {x y z : ℤ} {u v r : Time} {a : ℕ}

theorem Copy.inherit (step : Copy j z u y v) (occ : j.present y v)
    (h : root j x a z u) : root j x a y v := by
  refine .inherit h step.earlier ?_ (displayed p.qread j.w _ _ occ) step.hue.symm
  rw [abs_sub_comm]
  exact step.distance

theorem Segment.inherit (h : Segment j z u y v) (occ : j.present y v)
    (k : root j x a z u) : root j x a y v := by
  cases h with
  | one c => exact c.inherit occ k
  | arm c b => exact b.inherit occ (c.inherit b.old k)

/-- A fresh latent letter with a nonempty final isolation interval can
interrupt the search for an earlier color source on this slice.
Consequently defense at Exit.new also owes paths whose isolation
lasted less than half a dwell, under the same path and time guards. -/
def isolated (j : Stage p d) (y : ℤ) (r v : Time) :=
  ∃ t, r < t ∧ t ≤ v ∧ j.M.P.upper < t ∧ j.h y v = j.h y t ∧
    Ten.birth j.M.L j.h y t ∧ Ten.isolatedBefore j.M.L j.M.B j.h y t

theorem step (past : j.n = 0 ∨ j.M.P.upper ≤ r)
    (time : r < v) (pace : v ≤ r+readSlice p.base.plan j.n)
    (test : ∀ z, |z-y| ≤ (j.M.B:ℤ) → ∀ t, r < t → t ≤ v → Fourteen.guard j.M j.h z t true)
    (here : j.present y v) :
    (∃ z u, SelfOrg.recent p.base.plan j.n r u ∧ Segment j z u y v) ∨ isolated j y r v := by
  have own := test y (by simp)
  rcases source_or_birth past time.le pace own here with ⟨z,u,dist,rec,on,hue⟩|⟨t,h,k,late,same,b⟩
  · exact .inl ⟨z,u,rec,.one ⟨on,rec.1.trans_lt time,dist,j.sameHue hue⟩⟩
  rcases j.creation_source late (own t h k) b with ⟨side,bid⟩|iso
  · let l := Ten.shift y side j.M.B
    have dist : |l-y| ≤ (j.M.B:ℤ) := (stepLength (j:=j) (x:=y) (l:=side)).le
    obtain ⟨old,⟨s,st,hold⟩,signal⟩ := bid.1
    obtain ⟨m,g,f⟩ := exists_between (max_lt h st)
    have rm := (le_max_left _ _).trans_lt g
    have val : j.h l m = old := hold m ((le_max_right _ _).trans_lt g) f
    have vis : Fourteen.seenLetter j.M.L (j.h l m) := val.symm ▸ signal.1
    have mv := f.trans_le k
    obtain ⟨z,u,near,rec,on,color⟩ := issuer_stroke past rm.le (mv.le.trans pace)
      (fun t p q => test l dist t p (q.trans mv.le)) vis
    refine .inl ⟨z,u,rec,.arm (l:=l) (r:=m)
      ⟨on,rec.1.trans_lt rm,near,j.sameHue color⟩ ⟨vis.1,mv,dist,j.sameHue ?_⟩⟩
    rw [val,same]
    exact (j.bidRequest signal).2
  exact .inr ⟨t,h,k,late,same,b,iso⟩

end
end Gacs.Paper.Frontier.Stage.Attribution
