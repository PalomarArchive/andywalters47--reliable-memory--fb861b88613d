module

public import Gacs.Paper.Gap15.ClockInwardBody

/-! G · §§16.4–5 → §20.2. After thaw, every actual switch of a protected member on a warm early interval preserves or increments its age. We need no initial arm condition for this. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {i : ℕ}

structure BodyStrip (o : ℤ) (a b : Time) (i : ℕ) : Prop where
  fund : Gap15.funded j.s
  inside : 0 < i ∧ i+1 < j.s.Q
  dry : j.clearBand o a b
  safe : j.pitchGuard o a b
  warm : j.warmRow o a b
  low : ∀ u ∈ Set.Ico a b, j.belowAt o i u

namespace BodyStrip
variable {j : Stage p e} (s₀ : j.BodyStrip o a b i)

include s₀

theorem rows (v : Time) (d : v ∈ Set.Icc a b) : members j.r j.h o v :=
  j.whole_until s₀.fund s₀.inside s₀.warm s₀.safe s₀.low d

theorem older {w : Time} (on : k < j.s.Q) (late : EarlyStrip.margin j a < v)
    (hi : v ≤ b) (stamp : switch j.h (Nineteen.place j.s o k) w)
    (next : Seven.nextSwitch j.h (Nineteen.place j.s o k) w v) :
    (stateRow j.r j.h o w k).age.val ≤ (stateRow j.r j.h o v k).age.val := by
  let x := Nineteen.place j.s o k
  have row := s₀.rows v ⟨le_self_add.trans late.le,hi⟩
  have now := j.row_resident row on
  have deep := EarlyStrip.deep late
  obtain ⟨here,lag,paid⟩ := j.late_prior s₀.dry deep hi now next
  obtain ⟨_,g⟩ := j.clear_view s₀.dry _ _ deep hi now v le_rfl
    (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))
  obtain ⟨u,wu,uv,_,_,hit⟩ := observation j.ground.tests j.ground.regular.right
    j.ground.regular.finite stamp next here g
  have early : u < v := (lt_add_of_pos_right _ (by
    have := j.M.P.pos; positivity : 0 < j.M.P.lower/4)).trans_le uv
  have h : w ∈ Set.Ico a b := ⟨le_self_add.trans paid.le,next.1.trans_le hi⟩
  have before := s₀.rows w ⟨h.1,h.2.le⟩
  have zero := j.cold_all s₀.dry s₀.safe s₀.rows (EarlyStrip.old late lag)
    h.2.le (j.row_resident before on)
  have old := (j.body_switch s₀.fund s₀.inside s₀.dry s₀.safe s₀.warm s₀.low
    deep hi now (row.2.2 _ on).2 next).2 zero
  have high : (headAt j.r j.h ⟨x,w⟩).age.val < j.s.U-1 :=
    lt_trans (Nat.lt_succ_self _) (whole_early before s₀.inside on (s₀.low _ h))
  have open' := old.resolve_right (fun st => high.ne st.2.2.1)
  have eq := throughout j.ground.regular.right next wu.le early
  have head := (j.data_eq eq 0).1
  have valid : eligible (headAt j.r j.h ⟨x,u⟩)
      (noSplitWait (Control.cells (j.inputAt x u))) := by
    rw [head]
    exact ⟨open'.1,open'.2.1,open'.2.2.1.imp_right (fun p => p u wu.le early),open'.2.2.2⟩
  obtain ⟨_,_,step⟩ := j.running_step 0 (j.physical _ _ _ hit) valid now
  change (headAt j.r j.h ⟨x,w⟩).age.val ≤ (headAt j.r j.h ⟨x,v⟩).age.val
  dsimp only [x]
  rcases step with ⟨g,_⟩|⟨g,_⟩|⟨g,_⟩ <;>
    simp only [age,zero_mul,add_zero,head] at g <;> omega

end BodyStrip

end Stage

end
end Gacs.Paper.Frontier
