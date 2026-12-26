module

public import Gacs.Paper.Gap15.ClockInner

/-! G · §16.4 → §20.2. Within the low-age interior cone, a strict induction on the physical switch time pays every actual observation. Only the initial arbitrary March countdown costs extra. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage.Solid
variable {p : Design} {δ : ℝ} {j : Stage p δ} {o : ℤ} {w : Time} {i : ℕ}

theorem cone_read (h : j.Solid o a b)
    (tv : v ≤ b) (now : clipped j o x v)
    (paid : ∀ t, (j.pinTime a Twelve.reach) ≤ t → t ≤ v → switch j.h x t → clipped j o x t → j.bank (j.pinTime a Twelve.reach) 0 initialFee x t) :
    Timed j.r j.h (j.pinTime a Twelve.reach) ⟨x,v⟩ 0 initialFee := by
  by_cases small : j.fresh (j.pinTime a Twelve.reach) v
  · exact Reserved.at_time (j.initial_bank small le_rfl) rfl rfl rfl le_rfl
      (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered)) (march_range _).1
  have deep : (j.pinTime a Twelve.reach)+2*j.s.high < v := lt_of_not_ge small
  rw [two_mul,← add_assoc] at deep
  have hi : j.A.M.P.upper ≤ v := le_add_self.trans deep.le
  obtain ⟨w,lt,rem,stamp⟩ := Gap15.recent_live j.ground (h.view small tv now) now.1.1 hi
  obtain ⟨t,low,sw,eq,last⟩ := Thirteen.latest j.ground.regular.right j.ground.regular.finite x v
  have near : v < t+j.s.high := rem.trans_le (add_le_add_left (last _ lt stamp) _)
  have within : (j.pinTime a Twelve.reach) ≤ t := le_self_add.trans (le_of_add_le_add_right (deep.le.trans near.le))
  obtain ⟨_,_,age,rad⟩ := j.data_eq eq 0
  have bank := paid _ within low sw (now.change eq)
  exact (Reserved.at_time (q:=⟨x,v⟩) bank rfl age rad low near (march_range _).1)

theorem cone_switch (h : j.Solid o a b) (inner : 0 < i ∧ i+1 < j.s.Q)
    (low : ∀ u ∈ Set.Ico a b, j.belowAt o i u) (av : (j.pinTime a Twelve.reach) ≤ v)
    (tv : v ≤ b) (sw : switch j.h x v) (now : clipped j o x v) :
    j.bank (j.pinTime a Twelve.reach) 0 initialFee x v := by
  obtain ⟨n,rfl⟩ := switches_integer j.gridline sw
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases init : j.fresh (j.pinTime a Twelve.reach) n
    · exact j.initial_bank init le_rfl
    have pos : (0:Time) < n := zero_le.trans_lt (lt_of_not_ge init)
    obtain ⟨w,stamp,follows,_⟩ := Thirteen.prior j.ground.regular.finite pos sw
    obtain ⟨tested,g⟩ := h.view init tv now n le_rfl (lt_add_of_pos_right _
      (j.M.P.pos.trans_le j.M.P.ordered))
    have live : j.M.L.present (j.h x w) := by
      rcases prior_live j.A j.ground tested now.1.1 with ⟨z,_⟩|⟨x₀,d₀,h₀⟩
      · exact False.elim (pos.ne' z)
      have t' : leftValue j.h x n (j.h x w) :=
        ⟨w,follows.1,fun _ l₀ u₀ => throughout j.ground.regular.right follows l₀.le u₀⟩
      rwa [left_unique t' d₀]
    obtain ⟨u,wu,un,pay,eq,hit⟩ := observation j.ground.tests j.ground.regular.right
      j.ground.regular.finite stamp follows live g
    have early : u < n := (lt_add_of_pos_right _ (by
      have := j.M.P.pos; positivity : 0 < j.M.P.lower/4)).trans_le un
    have cap := Fourteen.upper j.ground.tests follows live (arm_self _ g) j.ground.regular.right
    have start : (j.pinTime a Twelve.reach) ≤ w := by
      have g : (j.pinTime a Twelve.reach)+2*j.s.high < n := lt_of_not_ge init
      have c : (n:Time) ≤ w+j.s.high := cap
      rw [two_mul,← add_assoc] at g
      exact le_self_add.trans (le_of_add_le_add_right (g.le.trans c))
    have prev (z : ℤ) (i : Time) (low : (j.pinTime a Twelve.reach) ≤ i) (l : i < n) (st : switch j.h z i)
        (old : clipped j o z i) : j.bank (j.pinTime a Twelve.reach) 0 initialFee z i := by
      obtain ⟨m,rfl⟩ := switches_integer j.gridline st
      exact ih m (by exact_mod_cast l) low (l.le.trans tv) st old
    have near (y : ℤ) (r : clipped j o y u) :
        Timed j.r j.h (j.pinTime a Twelve.reach) ⟨y,u⟩ 0 initialFee :=
      h.cone_read (early.le.trans tv) r
        (fun t low lo => prev _ t low (lo.trans_lt early))
    have act := j.physical _ _ _ hit

    exact now.next follows cap wu.le early pay act (h.ordinary inner low start tv now follows)
      (prev x w start follows.1 stamp) near

theorem cone_timed (h : j.Solid o a b) (inner : 0 < i ∧ i+1 < j.s.Q)
    (low : ∀ u ∈ Set.Ico a b, j.belowAt o i u)
    (now : clipped j o x b) :
    Timed j.r j.h (j.pinTime a Twelve.reach) ⟨x,b⟩ 0 initialFee := by
  exact h.cone_read le_rfl now (fun _ lo t => h.cone_switch inner low lo t)

end Stage.Solid

end
end Gacs.Paper.Frontier
