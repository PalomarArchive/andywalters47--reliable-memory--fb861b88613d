module

public import Gacs.Paper.Frontier.TraverseGoal

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal Control
noncomputable section

namespace Traverse
open Control Stage
set_option maxHeartbeats 820000
variable {p : Design} {δ : ℝ} {j : Stage p δ} {x y z : ℤ} {a t b u : Time} {i : Bool} {n : ℕ}
local notation "H" => j.M.P.upper
local notation "L" => j.M.P.lower
local notation "B₀" => j.M.B

theorem paid.site (g : paid j x a t) (day : u ∈ Set.Icc a t) :
    Fourteen.guard j.M j.h x u true := g _ (by simp) _ day

theorem paid.sub (g : paid j x a t) (lo : a ≤ b) (hi : u ≤ t) : paid j x b u :=
  fun y d v e => g y d v ⟨lo.trans e.1,e.2.trans hi⟩

theorem deny (no : ¬encounter j x i a t) (day : u ∈ Set.Icc a t) (up : j.present x u)
    (side : Ten.nearSide B₀ x i y) : ¬j.present y u :=
  fun seen => no ⟨u,day,up,y,side,seen⟩

theorem frontNear (sx : |y - Ten.shift x i B₀| < (B₀:ℤ)) :
    Ten.nearSide B₀ x i y := by
  rw [abs_lt] at sx
  cases i <;> simp [Ten.shift, Ten.nearSide] at sx ⊢ <;> omega

/-- A five-dwell stretch of vacancy across the facing side cannot
coexist with actual visible bids throughout. -/
theorem force (late : 2*H ≤ b) (g : paid j x a t) (lo : a ≤ b) (hi : b+5*H ≤ t)
    (up : ∀ u, b ≤ u → u ≤ b+5*H → j.present x u)
    (calls : ¬encounter j x i a t →
        ∀ u, b ≤ u → u ≤ b+5*H → j.calling x i u) : encounter j x i a t := by
  by_contra no
  let w := Ten.shift x i B₀
  have grd : ∀ q, |q-w| ≤ 2*(B₀:ℤ) → ∀ v, b ≤ v → v ≤ b+3*H → Fourteen.guard j.M j.h q v true := by
    intro q hq v bv vb
    refine g q ?_ v ⟨lo.trans bv,vb.trans ((add_le_add_right (mul_le_mul_of_nonneg_right
      (by norm_num : (3:Time) ≤ 5) zero_le) _).trans hi)⟩
    rw [abs_le] at hq ⊢
    cases i <;> simp [w,Ten.shift] at hq <;> omega
  have missing (u : Time) (l : b ≤ u) (h : u ≤ b+5*H)
      (y : ℤ) (d : |y-w| < (B₀:ℤ)) : ¬j.present y u :=
    deny no ⟨lo.trans l,h.trans hi⟩ (up _ l h) (frontNear (j:=j) d)
  have pos : (0:ℤ) < B₀ := by exact_mod_cast j.M.width
  apply Stage.no_empty late grd (fun _ l h => missing _ l h w (by simpa using pos))
    (fun _ l h y _ d => missing _ l h y d)
  refine ⟨i,?_⟩
  intro u l h
  rw [show Ten.shift w (!i) B₀ = x by cases i <;> simp [w,Ten.shift]]
  exact calls no u l h

theorem prolonged (g : paid j x a t)
    (run : ∀ u ∈ Set.Icc a t, j.present x u)
    (lo : a+612*H ≤ b) (hi : b+5*H ≤ t)
    (visible : ∀ u, b ≤ u → u ≤ b+5*H → (j.data x u).kind.live) :
    encounter j x i a t := by
  have ab : a ≤ b := le_self_add.trans lo
  apply force (((mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans le_add_self).trans lo) g ab hi (fun u l h => run u ⟨ab.trans l,h.trans hi⟩)
  intro no v l h
  have vt := h.trans hi
  refine ⟨j.ground.letters _ (visible v l h), ?_⟩
  have same : IntervalChecks j.M j.h x a v :=
    ⟨j.ok.2,j.ground.regular.right,j.ground.regular.finite,
      fun u au uv => run _ ⟨au,uv.trans vt⟩,
      fun u au uv => g.site ⟨au,uv.trans vt⟩⟩
  apply Seventeen.announced j.issuer (j:=i) same _ (fun u c au uc cv _ =>
    .inr (j.issuer.blank (fun ⟨y,n⟩ => deny no ⟨au,(uc.trans cv).trans vt⟩ n.1 n.2.2.1 n.2.1))) (lo.trans l)
  intro u au uv
  have w := run _ ⟨au,uv.trans vt⟩
  have pos : (0:ℤ) < B₀ := by exact_mod_cast j.M.width
  exact deny no ⟨au,uv.trans vt⟩ w (frontNear (j:=j) (by simpa using pos))

end Traverse

end
end Gacs.Paper.Frontier
