module

public import Gacs.Paper.Gap15.ClockBurn

/-! G · §16.4 → §20.2. Price the terminal residence of a continuously live extension on the actual physical schedule. Include pending reads before the start, the corrupted zero timer and a stale initial freeze. -/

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

/-- Any predicate of the living central record that survives
each live-to-live call holds throughout a real checked run.
A read before the left end uses the held central record. -/
theorem live_preserves (P : Control.D j.s → Prop)
    (step : ∀ (i : Ten.Input (Control.S j.s)) z, Control.Follows i z →
      i.center.2.kind.live → z.kind.live → P i.center.2 → P z)
    (run : Fourteen.IntervalChecks j.M j.h x a b)
    (life : ∀ t ∈ Set.Icc a b, (j.data x t).kind.live)
    (atStart : P (j.data x a)) (date : t ∈ Set.Icc a b) : P (j.data x t) := by
  by_contra late
  obtain ⟨v,av,vt,sw,fail,prev⟩ := firstExit (P:=fun y => P (j.cell y).2)
    (x:=x) run.regular run.finite date.1 atStart late
  have vb := vt.trans date.2
  have pos := zero_le.trans_lt av
  obtain ⟨u,c,n,_⟩ := Thirteen.prior run.finite pos sw
  have same : j.h x (max u a) = j.h x u :=
    throughout run.regular n (le_max_left _ _) (max_lt n.1 av)
  have live : j.M.L.present (j.h x u) := by
    rw [←same]
    exact run.occupied _ (le_max_right _ _) ((max_lt n.1 av).le.trans vb)
  obtain ⟨w,_,_,_,eq,hit⟩ := observation run.passed run.regular run.finite c n live
    (run.checks _ av.le vb)
  have get : j.data x w = j.data x (max u a) :=
    congrArg (fun z => (j.cell z).2) (eq.trans same.symm)
  apply fail
  apply step (j.inputAt x w) (j.data x v) (j.physical _ _ _ hit) _
    (life v ⟨av.le,vb⟩)
  · change P (j.data x w)
    rw [get]
    exact prev _ (le_max_right _ _) (max_lt n.1 av)
  change (j.data x w).kind.live
  rw [get]
  exact life _ ⟨le_max_right _ _,(max_lt n.1 av).le.trans vb⟩

theorem burn_time (run : Fourteen.IntervalChecks j.M j.h x a b)
    (life : ∀ t ∈ Set.Icc a b, (j.data x t).kind.live)
    (last : (j.data x a).repair.age.val = j.s.U-1)
    (out : (j.data x b).kind ≠ .member) : b < a+267*j.s.high := by
  by_contra! late
  have h : a ≤ b := le_self_add.trans late
  let P (z : Control.D j.s) := z.kind = .member ∨ z.repair.age.val = j.s.U-1
  have holds {t : Time} := j.live_preserves (t:=t) P
    (fun _ _ call old now prev => (burn_step call old prev).1 now)
    run life (.inr last)
  let work (z : j.L.S) := armDeath (j.cell z).2
  have ended : work (j.h x b) = 0 := by
    refine Fourteen.ready run (work:=work) (fun _ => armDeath_bound _) ?_ ?_
    · intro t z l r action
      exact (burn_step (j.physical _ _ _ action) (life _ ⟨l,r⟩) (holds ⟨l,r⟩)).2
    change a+tau 266 j.s.high ≤ b
    norm_num [tau]
    exact late
  change armDeath (j.data x b) = 0 at ended
  have still := life b ⟨h,le_rfl⟩
  rw [armDeath,ite_eq_left ⟨still,out⟩] at ended
  have pos := (Fourteen.range (j.data x b).death (by decide)).1
  split at ended <;> omega

end Stage

end
end Gacs.Paper.Frontier
