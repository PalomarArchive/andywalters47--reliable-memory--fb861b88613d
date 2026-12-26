module

public import Gacs.Paper.Frontier.ReachStart

/-! §21.5. A directed germ birth can only take an age from the prior
live bidder. Its previous bid is read before the expansion cutoff. -/

@[expose] public section

namespace Gacs.Paper.Control
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen
open Ten (Input)
variable {s : Level} {i : Input (S s)} {d : D s}
theorem Follows.bidRoom (a : Follows i d) (g : d.kind = .germ) {b : Bool}
    (q : d.repair.wish b = .germ) : d.core.val.age.val + 48 < s.U := by
  have w := a.germWants g b q
  have old : i.center.2.kind = .germ := w.1
  have top : i.center.2.core.val.age.val < Gap15.stopAt s := w.2.2.2.1
  have live : d.kind.live := by rw [g]; decide
  have was : i.center.2.kind.live := by rw [old]; decide
  have ages := congrArg Head.age (a.head live.1)
  have sz := (stages s).1
  have big : s.stop+4*s.Q = s.U := rfl
  unfold Gap15.stopAt Gap15.shrinkAges at top
  rcases (a.survivor was live).2 with ⟨_,h⟩|⟨_,_,h⟩
  · rw [h] at ages
    change d.core.val.age = ageOut i at ages
    rw [ages]
    have inc := age_limit (i:=i) (fun m => Kind.noConfusion (m.symm.trans old))
    omega
  rw [h] at ages
  change d.core.val.age = zeroAge s at ages
  rw [ages]
  change 0 + 48 < s.U
  omega
end Gacs.Paper.Control

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal Control
noncomputable section

namespace Reach
variable {p : Design} {d : ℝ} {j : Stage p d} {y : ℤ} {t : Time}

theorem bidRoom (init : j.startBirth)
    (safe : ∀ v ≤ t, Fourteen.guard j.M j.h y v true)
    (on : j.present y t) (g : (j.data y t).kind = .germ) {b : Bool}
    (q : (j.data y t).repair.wish b = .germ) :
    (j.data y t).core.val.age.val + 48 < j.s.U := by
  obtain ⟨v,early,sw,eq,_⟩ := latest j.ground.regular.right j.ground.regular.finite y t
  change j.h y t = j.h y v at eq
  unfold Stage.data at g q
  change j.M.L.present (j.h y t) at on
  rw [eq] at on g q
  have checked := safe v early
  have old : ¬ Control.firstRead (j.data y v) :=
    fun h => Kind.noConfusion (h.1.symm.trans g)
  obtain ⟨r,stamp,next,present,_,_⟩ := Stage.trace_old init checked sw on old
  obtain ⟨u,_,lag,_,_,act⟩ := observation j.ok.2 j.ground.regular.right
    j.ground.regular.finite stamp next present checked
  unfold Stage.data
  rw [eq]
  exact (j.physical _ _ _ act).bidRoom g q

end Reach

end
end Gacs.Paper.Frontier
