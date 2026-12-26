module

public import Gacs.Paper.Frontier.Column
public import Gacs.Paper.Gap15.RimElapsed

/-! §§15.6, 20.2. The dwell price of an arbitrary age gain on one cell that stays
an unfrozen member. `Stage.duration` is the special case that spans a whole period.
No colour, low row or last switch is assumed. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {u v : Time}

theorem price_switch (run : MemberRun j.A x u v)
    (free : ∀ t ∈ Set.Ico u v, (j.A.F (j.h x t)).frozen.val = 0)
    (endAt : switch j.h x v) :
    u + ((132*((j.A.F (j.h x v)).age.val-(j.A.F (j.h x u)).age.val)-154 : ℕ):Time)*j.s.low ≤ v := by
  obtain ⟨ps,q⟩ := to_switch run free endAt
  obtain ⟨zero,amount⟩ := Tick.total q
  have links : Chain (link150 j.A) ⟨x,u⟩ ps ⟨x,v⟩ :=
    Fifteen.weaken q (fun _ _ k => .inl (.inl k.upright))
  have cost := Fifteen.partial_cost j.A j.c.wait links
  rw [zero] at cost
  have time := Fifteen.full_time j.A ⟨links,(Tick.count q).1.trans (by omega)⟩
    (Fifteen.weaken q (fun _ _ k => k.dwell)) (Fifteen.weaken q (fun _ _ k => k.no_transfer))
  change ((j.A.F (j.h x v)).age.val:ℤ)-(j.A.F (j.h x u)).age.val ≤ _ at amount
  have count : 132*((j.A.F (j.h x v)).age.val-(j.A.F (j.h x u)).age.val)-154 ≤
      ps.length-(delta+1) := by
    norm_num [p₁,p₀,delta] at cost ⊢
    omega
  exact (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) zero_le) _).trans time

/-- The same price at any end date: go back to the last switch. -/
theorem price (run : MemberRun j.A x u v)
    (free : ∀ t ∈ Set.Ico u v, (j.A.F (j.h x t)).frozen.val = 0) :
    u + ((132*((j.A.F (j.h x v)).age.val-(j.A.F (j.h x u)).age.val)-154 : ℕ):Time)*j.s.low ≤ v := by
  obtain ⟨w,wv,sw,eq,last⟩ := Thirteen.latest j.ground.regular.right j.ground.regular.finite x v
  rcases le_total u w with uw|wu
  · have paid := price_switch (run.during le_rfl uw wv)
      (fun t h => free t ⟨h.1,h.2.trans_le wv⟩) sw
    have age : (j.A.F (j.h x v)).age.val = (j.A.F (j.h x w)).age.val :=
      congrArg (fun c => (j.A.F c).age.val) eq
    simp only [age]
    exact paid.trans wv
  have same : j.h x v = j.h x u := by
    by_contra ne
    obtain ⟨t,ut,tv,st⟩ := change_between j.ground.regular.right run.first ne
    exact (wu.trans_lt ut).not_ge (last t tv st)
  have age : (j.A.F (j.h x v)).age.val = (j.A.F (j.h x u)).age.val :=
    congrArg (fun c => (j.A.F c).age.val) same
  simp only [age,Nat.sub_self,mul_zero,Nat.zero_sub,Nat.cast_zero,zero_mul,add_zero]
  exact run.first

/-- Along a rim strip the pins thaw after 2817 upper dwells. From then on each
cell of the row pays the full price, wherever the strip ends below the cut. -/
theorem RimStrip.price {o : ℤ} {a b : Time} {i k : ℕ} (strip : j.RimStrip o a b i)
    (on : k < j.s.Q) (first : a+2820*j.s.high ≤ u) (order : u ≤ v) (last : v ≤ b) :
    let y := Nineteen.place j.s o k
    u + ((132*((j.A.F (j.h y v)).age.val-(j.A.F (j.h y u)).age.val)-154 : ℕ):Time)*j.s.low ≤ v := by
  intro y
  have high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have au : a ≤ u := le_self_add.trans first
  have run : MemberRun j.A y u v :=
    ⟨j.ground,order,fun t h => ((strip.rows t ⟨au.trans h.1,h.2.trans last⟩).2.2 _ on).2,
      fun t h => strip.safe _ on _ ⟨au.trans h.1,h.2.trans last⟩⟩
  refine Stage.price run fun t h => ?_
  exact j.thawed_rim strip.dry strip.safe (fun _ g => (strip.rows _ g).cohort)
    (lt_of_lt_of_le (add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) high) _)
      (first.trans h.1)) (h.2.le.trans last) (j.rim_self on)
    (j.row_resident (strip.rows _ ⟨au.trans h.1,h.2.le.trans last⟩) on)

end Stage
end
end Gacs.Paper.Frontier
#print axioms Gacs.Paper.Frontier.Stage.price
#print axioms Gacs.Paper.Frontier.Stage.RimStrip.price
