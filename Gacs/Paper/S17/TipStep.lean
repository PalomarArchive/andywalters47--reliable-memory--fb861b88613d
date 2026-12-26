module

public import Gacs.Paper.S17.TipPorts

/-! §17.2. Complete a paid step in the end cone. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

/-- Each overlapping lower call reads a true old member and
can add at most one to the measured age. -/
theorem band_step (on : tipIn j.s i m k)
    (warm : a+2*j.M.P.upper ≤ b)
    (old : ∀ w ∈ Set.Icc a b, j.TipBand x i (m+1) w)
    (clean : j.testedTip x i (m+1) a t)
    (bt : b < t) (cost : t ≤ b+j.M.P.lower/4) :
    member j.A (Nineteen.place j.s x k) t ∧
      roomFor j.s m (stateRow j.r j.h x t k).age.val := by
  let y := Nineteen.place j.s x k
  let P := fun u => (j.A.F u).kind = .member ∧ roomFor j.s m (j.A.F u).age.val
  have h := on.relax (Nat.le_succ _)
  have ready (w : Time) (g : w ∈ Set.Icc a b) : P (j.h y w) :=
    ⟨(old _ g).life k h,((old _ g).sub (Nat.le_succ _)).paid k on⟩
  have start : a+j.M.P.upper ≤ b := le_trans
    (by rw [two_mul];exact add_le_add_right le_self_add _) warm
  have ab := le_self_add.trans start
  change P (j.h y t)
  by_contra lost
  obtain ⟨v,bv,vt,flip,no,still⟩ := firstExit (x:=y) (P:=P)
    j.ground.regular.right j.ground.regular.finite bt.le (ready b ⟨ab,le_rfl⟩) lost
  obtain ⟨s,seen,step,_⟩ := Thirteen.prior j.ground.regular.finite (zero_le.trans_lt bv) flip
  have was : P (j.h y s) := by
    rcases le_total b s with l|l
    · exact still _ l step.1
    change P (j.A.h y s)
    rw [←throughout j.ground.regular.right step l bv]
    exact ready b ⟨ab,le_rfl⟩
  have active : (j.A.F (j.h y s)).kind.live := by rw [was.1];trivial
  obtain ⟨u,_,lag,time,_,read⟩ := Fourteen.observation j.ground.tests j.ground.regular.right
    j.ground.regular.finite seen step (j.ground.letters _ active).1
      (clean k h v ⟨ab.trans bv.le,vt⟩)
  have us : u ∈ Set.Icc a b :=
    ⟨(lt_of_add_lt_add_right ((start.trans bv.le).trans_lt time)).le,
      le_of_add_le_add_right (lag.trans (vt.trans cost))⟩
  have w := j.whole_write (j.physical (atTime j.h u) y _ read)
    (ready u us).1 ((old _ us).ports_at on (clean k h u ⟨us.1,us.2.trans bt.le⟩))
    (ready u us).2.early
  refine no ⟨w.1,?_⟩
  have prev : roomFor j.s (m+1) (j.cell (j.h y u)).2.repair.age.val := (old _ us).paid k h
  have wage := w.2
  change (j.cell (j.h y v)).2.repair.age.val ≤ (j.cell (j.h y u)).2.repair.age.val+1 at wage
  change roomFor j.s m (j.cell (j.h y v)).2.repair.age.val
  unfold roomFor at *
  omega

end Stage

end
end Gacs.Paper.Frontier
