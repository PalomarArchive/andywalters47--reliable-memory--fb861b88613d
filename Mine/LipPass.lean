module

public import Mine.LipRoad
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! §17.2. Two rays that pass each other between neighbouring columns can be joined there. One runs from x
towards y, the other from y towards x. Whichever call comes later, the state of x on the first ray is at
most one ahead of the state of y on the second. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fifteen Nineteen Twenty Seventeen
open LipCount
open Fourteen hiding potential height
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x y : ℤ} {lo hi t s σ τ b e : Time} {r k : Bool} {C D : ℤ}

/-- A step of x that is not forward keeps the comparison. -/
theorem LipCount.Ahead.back {s : Level} {x z y : Cell s} {n : ℤ} (h : Ahead k C x y) (go : shifts x z n)
    (addr : z.addr = x.addr) (small : n = 0 ∨ n = signed k (-1)) : Ahead k (C+2) z y := by
  intro a ha
  obtain ⟨c,hc,lo,hi⟩ := h _ (shift_back go ha)
  have cd : centerDist z = centerDist x := by unfold centerDist; rw [addr]
  refine ⟨c,hc,?_⟩
  unfold potential height at *
  rw [cd]
  rcases small with rfl|rfl <;> cases k <;>
    simp only [signed,Bool.false_eq_true,ite_false,ite_true] at lo hi ⊢ <;> constructor <;> omega

/-- The call of y reads while the call of x is still out. -/
theorem over (P : Pair j x y r lo hi) (c : Call j x σ b) (c' : Call j y τ e) (warm : lo+j.M.P.upper ≤ σ)
    (στ : σ ≤ τ) (τb : τ < b) (τhi : τ ≤ hi) (mx : (j.data x σ).kind = .member)
    (mxb : (j.data x b).kind = .member) (my : (j.data y σ).kind = .member)
    (myτ : (j.data y τ).kind = .member) (mye : (j.data y e).kind = .member)
    (M : Matched (spot j x σ) (spot j y σ) r) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (one : Ahead k C (spot j x b) (spot j y σ)) (two : Ahead (!k) D (spot j y e) (spot j x τ)) :
    Ahead k (C+D+6) (spot j x b) (spot j y e) := by
  have stand : spot j x τ = spot j x σ := spot_congr (c.still τ στ τb)
  have back : Ahead k D (spot j x σ) (spot j y e) := by
    have := two.symm
    rwa [Bool.not_not,stand] at this
  have addr : (spot j x b).addr = (spot j x σ).addr := addr_call c.act mx mxb (spot_regular mx)
  have join (st : Steps j x σ k) (go : shifts (spot j x σ) (spot j x b) (signed k 1)) :
      Ahead k (C+D+6) (spot j x b) (spot j y e) :=
    ((meet P c mx mxb st go warm στ τb τhi my myτ M one).2 e c' mye).mono (by omega)
  cases turned c.act mx mxb with
  | stay h => exact (back.back h addr (.inl rfl)).mono (by omega)
  | rise h bare due =>
    cases k
    · exact (back.back h addr (.inr rfl)).mono (by omega)
    exact join (.up rfl bare due) h
  | pull h mark _ go =>
    by_cases same : (j.data x σ).raise = k
    · refine join (.pull same mark go) ?_
      change shifts _ _ (sign (j.data x σ).raise) at h
      rw [same] at h
      cases k <;> exact h
    refine (back.back h addr (.inr ?_)).mono (by omega)
    change sign (j.data x σ).raise = _
    generalize (j.data x σ).raise = q at same ⊢
    cases q <;> cases k <;> simp_all [sign,signed]

/-- Two rays that pass between x and y. -/
theorem pass (P : Pair j x y r lo hi) (q : Seen j x t σ b) (q' : Seen j y s τ e)
    (warm : lo+j.M.P.upper ≤ σ) (warm' : lo+j.M.P.upper ≤ τ) (τt : τ ≤ t) (σs : σ ≤ s) (thi : t ≤ hi)
    (shi : s ≤ hi) (mx : (j.data x σ).kind = .member) (mxt : (j.data x t).kind = .member)
    (my : (j.data y σ).kind = .member) (nx : (j.data x τ).kind = .member)
    (ny : (j.data y τ).kind = .member) (nyt : (j.data y s).kind = .member)
    (M : Matched (spot j x σ) (spot j y σ) r) (N : Matched (spot j y τ) (spot j x τ) (!r))
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (one : Ahead k C (spot j x t) (spot j y σ)) (two : Ahead (!k) D (spot j y s) (spot j x τ)) :
    Ahead k (C+D+6) (spot j x t) (spot j y s) := by
  have ex : j.data x t = j.data x b := by unfold data; rw [q.same]
  have ey : j.data y s = j.data y e := by unfold data; rw [q'.same]
  rcases le_or_gt b τ with late|τb
  · have h := two.symm
    rw [Bool.not_not,spot_congr ((q.rest τ late τt).trans q.same.symm)] at h
    exact h.mono (by omega)
  rcases le_or_gt e σ with late|σe
  · rw [spot_congr ((q'.rest σ late σs).trans q'.same.symm)] at one
    exact one.mono (by omega)
  rw [spot_congr q.same] at one ⊢
  rw [spot_congr q'.same] at two ⊢
  rw [ex] at mxt
  rw [ey] at nyt
  rcases le_total σ τ with στ|τσ
  · exact over P q.call q'.call warm στ τb (τt.trans thi) mx mxt my ny nyt M hC hD one two
  have h := over P.flip q'.call q.call warm' τσ σe (σs.trans shi) ny nyt nx mx mxt N hD hC two
    (by rwa [Bool.not_not])
  have := h.symm
  rw [Bool.not_not] at this
  exact this.mono (by omega)
end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.pass
