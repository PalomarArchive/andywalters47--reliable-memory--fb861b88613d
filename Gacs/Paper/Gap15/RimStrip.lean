module

public import Gacs.Paper.Gap15.RimThaw
public import Gacs.Paper.Gap15.ClockArrival

/-! §16.4 → §19. The monotone member clocks and safe prefix of each program run require just one exterior pitch on each side. There is no clearance premise on the remainder of either arm. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}
theorem rim_switch {i : ℕ}
    (f : Gap15.funded j.s) (inner : 0 < i ∧ i+1 < j.s.Q)
    (dry : j.rimClear o a b) (safe : j.pitchGuard o a b)
    (warm : j.warmRow o a b) (low : ∀ u ∈ Set.Ico a b, j.belowAt o i u)
    (deep : ¬j.fresh a v) (hi : v ≤ b)
    (now : resident j.r j.h o ⟨x,v⟩) (m : (headAt j.r j.h ⟨x,v⟩).kind = .member)
    (next : Seven.nextSwitch j.h x w v) :
    ¬j.crosses x w v ∧ ((headAt j.r j.h ⟨x,w⟩).frozen.val = 0 → j.ordinary x w v) := by
  obtain ⟨n,hn,rfl⟩ := j.in_pitch now m
  have entry := le_self_add.trans (j.rim_prior dry (j.rim_self hn) deep hi now next).2.2.le
  have h : w ∈ Set.Ico a b := ⟨entry,next.1.trans_le hi⟩
  have whole := j.whole_until f inner warm safe low ⟨h.1,h.2.le⟩
  let z := headAt j.r j.h ⟨Nineteen.place j.s o n,w⟩
  have early : z.age.val < j.s.U-1 :=
    lt_trans (Nat.lt_succ_self _) (whole_early whole inner hn (low _ h))
  refine ⟨fun c => early.ne c.2.1,fun cold => .inl ⟨?_,cold,.inr ?_,early,.inr (whole.2.2 n hn).2⟩⟩
  · have k : z.kind = .member := (whole.2.2 n hn).2
    change z.kind.live;rw [k];trivial
  intro u wu uv
  have k : u ∈ Set.Icc a b := ⟨entry.trans wu,uv.le.trans hi⟩
  exact ports_no_split (j.whole_read hn (j.whole_until f inner warm safe low k) (safe _ hn u k))


variable {i : ℕ}
structure RimStrip (o : ℤ) (a b : Time) (i : ℕ) : Prop where
  fund : Gap15.funded j.s
  inside : 0 < i ∧ i+1 < j.s.Q
  dry : j.rimClear o a b
  safe : j.pitchGuard o a b
  warm : j.warmRow o a b
  low : ∀ u ∈ Set.Ico a b, j.belowAt o i u

namespace RimStrip
variable {j : Stage p e} (s₀ : j.RimStrip o a b i)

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
  obtain ⟨here,lag,paid⟩ := j.rim_prior s₀.dry (j.rim_self on) deep hi now next
  obtain ⟨_,g⟩ := j.rim_view s₀.dry (j.rim_self on) deep hi v le_rfl
    (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))
  obtain ⟨u,wu,uv,_,_,hit⟩ := observation j.ground.tests j.ground.regular.right
    j.ground.regular.finite stamp next here g
  have early : u < v := (lt_add_of_pos_right _ (by
    have := j.M.P.pos; positivity : 0 < j.M.P.lower/4)).trans_le uv
  have h : w ∈ Set.Ico a b := ⟨le_self_add.trans paid.le,next.1.trans_le hi⟩
  have before := s₀.rows w ⟨h.1,h.2.le⟩
  have zero := j.thawed_rim s₀.dry s₀.safe (fun _ l => (s₀.rows _ l).cohort) (EarlyStrip.old late lag)
    h.2.le (j.rim_self on) (j.row_resident before on)
  have old := (j.rim_switch s₀.fund s₀.inside s₀.dry s₀.safe s₀.warm s₀.low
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

theorem monotone (on : k < j.s.Q) (late : EarlyStrip.margin j a ≤ t)
    (time : t ≤ v) (hi : v ≤ b) :
    (stateRow j.r j.h o t k).age.val ≤ (stateRow j.r j.h o v k).age.val := by
  let P := fun y : j.L.S => (stateRow j.r j.h o t k).age.val ≤ (j.r.state y).age.val
  let x := Nineteen.place j.s o k
  by_contra bad
  obtain ⟨m,l,h,sw,fail,seen⟩ := firstExit (P:=P) (x:=x)
    j.ground.regular.right j.ground.regular.finite time le_rfl bad
  obtain ⟨w,stamp,next,_⟩ := Thirteen.prior j.ground.regular.finite (zero_le.trans_lt l) sw
  have same : j.h x (max w t) = j.h x w :=
    throughout j.ground.regular.right next (le_max_left _ _) (max_lt next.1 l)
  have past := seen _ (le_max_right _ _) (max_lt next.1 l)
  change P (j.h x (max w t)) at past
  rw [same] at past
  exact fail (le_trans past (s₀.older on (late.trans_lt l) (h.trans hi) stamp next))

theorem before_cut (on : k < j.s.Q)
    (lo : a+j.s.high ≤ v) (hi : v ≤ b) :
    resident j.r j.h o ⟨Nineteen.place j.s o k,v⟩ ∧ (headAt j.r j.h ⟨Nineteen.place j.s o k,v⟩).age.val < j.s.U-1 := by
  have rows (w : Time) (z : w ∈ Set.Ico a v) :=
    s₀.rows w ⟨z.1,z.2.le.trans hi⟩
  have below (w : Time) (z : w ∈ Set.Ico a v) :=
    s₀.low w ⟨z.1,z.2.trans_le hi⟩
  have safe : j.pitchGuard o a v :=
    fun k q t z => s₀.safe k q t ⟨z.1,z.2.trans hi⟩
  exact ⟨j.row_resident (s₀.rows v ⟨le_self_add.trans lo,hi⟩) on,
    (j.whole_survives s₀.inside on lo safe rows below).2⟩


end RimStrip

theorem BodyStrip.localize {j : Stage p e} (r : j.BodyStrip o a b i) :
    j.RimStrip o a b i :=
  ⟨r.fund,r.inside,j.outer_rim r.dry,r.safe,r.warm,r.low⟩

theorem RimStrip.expand {j : Stage p e} (r : j.RimStrip o a b i)
    (clear : j.clearBand o a b) : j.BodyStrip o a b i :=
  ⟨r.fund,r.inside,clear,r.safe,r.warm,r.low⟩

end Stage

end
end Gacs.Paper.Frontier

