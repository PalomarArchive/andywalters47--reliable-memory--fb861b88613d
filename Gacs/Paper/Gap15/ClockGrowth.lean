module

public import Gacs.Paper.Gap15.ClockArms

/-! G · §16.4 → §20.2. Charge each actual activation once when an extension site has a single period of occupancy. No bound on the number of ordinary switches is imposed. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ}

def armRun (o : ℤ) (a b : Time) :=
  ∀ (m : ArmPlace j.s) u v, a ≤ u → v ≤ b →
    j.extended o m u → j.extended o m v →
      ∀ w, u ≤ w → w ≤ v → (headAt j.r j.h ⟨armSite j.s o m,w⟩).kind.live

def arose (o : ℤ) (m : ArmPlace j.s) (t : Time) :=
  j.extended o m t ∧ switch j.h (armSite j.s o m) t ∧
    ∃ w, Seven.nextSwitch j.h (armSite j.s o m) w t ∧
      ¬(headAt j.r j.h ⟨armSite j.s o m,w⟩).kind.live

theorem at_most_one {m : ArmPlace j.s} (run : j.armRun o a b)
    (early : a ≤ u) (late : v ≤ b) (q : j.arose o m u) (f : j.arose o m v) :
    v ≤ u := by
  by_contra! e
  obtain ⟨w,next,d⟩ := f.2.2
  exact d (run m u v early late q.1 f.1 w
    (le_of_not_gt fun l => e.not_ge (next.2.2 _ l q.2.1)) next.1.le)

/-- Pick a real activation date when there is one. No switch
enables two charges to the same physical key. The default
contributes at most one unused date. -/
theorem covers_arms (run : j.armRun o a b) :
    ∃ dates : Finset Time, dates.card ≤ 4*j.s.Q ∧
      ∀ m t, a ≤ t → t ≤ b → j.arose o m t → t ∈ dates := by
  classical
  have pick (m : ArmPlace j.s) :
      ∃ d, ∀ t, a ≤ t → t ≤ b → j.arose o m t → t = d := by
    by_cases q : ∃ u, a ≤ u ∧ u ≤ b ∧ j.arose o m u
    · obtain ⟨u,au,ub,up⟩ := q
      exact ⟨u,fun t at' tb hit => le_antisymm (j.at_most_one run au tb up hit)
        (j.at_most_one run at' ub hit up)⟩
    exact ⟨0,fun t l h e => (q ⟨t,l,h,e⟩).elim⟩
  choose date hd using pick
  refine ⟨Finset.univ.image date, Finset.card_image_le.trans ?_,?_⟩
  · simp [ArmPlace];omega
  intro m t at' tb s
  rw [hd m t at' tb s]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

end Stage

end
end Gacs.Paper.Frontier
