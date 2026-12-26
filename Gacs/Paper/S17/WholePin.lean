module

public import Gacs.Paper.S17.WholeLate

/-! §16.4 → §20.2. A zero reading is admissible before the ordinary period count. -/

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

/-- Before the first terminal reading, even a newly reset zero clock
has ordinary upper drift throughout pulse removal. There is no
positive initial age hypothesis. -/
theorem pin_upper (r : MemberRun j.A x a b) (short : b ≤ j.pinTime a Twelve.reach)
    (safe : ∀ t ∈ Set.Icc a b, (j.A.F (j.h x t)).age.val < j.s.U-1)
    (upper : (j.A.F (j.h x a)).age.val+4223 ≤ j.s.Q) :
    (j.A.F (j.h x b)).age.val ≤ j.s.Q := by
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x r.first
  have ticks := j.pin_ticks r g short
  let age (i : ℕ) := (j.A.F (j.h x (g.date i))).age
  have up (i : ℕ) (l : i ≤ g.n) : (age i).val ≤ (age 0).val+i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      have prev := ih (Nat.le_of_succ_le l)
      have m : |offset (age i) (age (i+1))| ≤ 1 := j.pin_step r g l
      have k : (age (i+1)).val < j.s.U-1 := safe _ ⟨(g.point l).1,(g.point l).2.1⟩
      have h := (ordinary_upper m).resolve_right (fun q => k.ne q.2)
      omega
  have end' := up g.n le_rfl
  simp only [age,g.first,g.last] at end'
  omega

namespace Closed
variable {j : Stage p d} (e : j.Closed) {side : Bool}

/-- If the initial common period has already been visible for one
upper dwell, no pending height move can carry the central zero
clock backwards to the last age. -/
theorem exterior_low (f : Gap15.funded j.s) (clean : j.pitchGuard e.y u b)
    (warm : j.warmRow e.y u b)
    (low : ∀ t ∈ Set.Ico u b, e.reading side t + j.s.Q < j.s.U)
    (past : u+j.M.P.upper ≤ t) (prior : t ≤ b) :
    e.reading side t < j.s.U-1 := by
  let i := slot j side false 0
  have inner : 0 < i ∧ i+1 < j.s.Q := strict_slot _ _
  have on := Nat.lt_of_succ_lt inner.2
  have before (w : Time) (h : w ∈ Set.Ico u b) : j.belowAt e.y i w :=
    e.center_below (low w h)
  have clear : j.pitchGuard e.y u t :=
    fun k q v r => clean k q v ⟨r.1,r.2.trans prior⟩
  have q := j.whole_survives inner on past clear
    (fun w h => j.whole_until f inner warm clean before ⟨h.1,h.2.le.trans prior⟩)
    (fun w h => before w ⟨h.1,h.2.trans_le prior⟩)
  unfold reading
  rw [←e.ray_zero side false,e.ray_address side false (show 0 ≤ Twelve.reach by omega)]
  exact q.2

end Closed
end Stage

end
end Gacs.Paper.Frontier
