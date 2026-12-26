module

public import Gacs.Paper.Frontier.TraverseTrack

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
local notation "W₀" => (B p.plan.R (j.n+1):ℤ)
local notation "D₀" => (SelfOrg.due p.plan j.n n : Time)
variable {r v : Time} {k : ℕ}
namespace Shadow
variable {w : Time} (m : Shadow j x i a t)
include m

theorem sameOrder (near : Ten.nearSide B₀ x i y)
    (low : a+H ≤ w) (wu : w ≤ u) (short : u ≤ w+2*H)
    (high : u ≤ t) (safe : Control.reserve (j.data y w) 48)
    {μ ν : Option Bool} (old : badge (j.data y w) i μ) (now : badge (j.data y u) i ν) :
    μ = ν := by
  have day : u ≤ w+25*H := short.trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have link : j.fundedAt y w u (record (j.data y w) i) := by
    apply pay_calls _ wu
      (fun _ h k => m.shield y (rearStrip (j:=j) near) _
        ⟨le_self_add.trans (low.trans h.le),k.trans high⟩)
      ⟨safe,Iff.rfl,fun _ => ⟨le_rfl,le_rfl⟩⟩ (fun _ _ h => h.1.1.1)
    intro v wv vu _ r rv lag _ act _ pay was
    exact recordStep (budget40 (vu.trans day) (by push_cast;exact pay)) was act
      (fun _ => m.rearNoMove near low (rv.le.trans (vu.trans high)) (wv.trans lag))
  obtain ⟨n,pay,trace,_⟩ := link
  exact sameBadge m.wide (budget40 day pay) trace old now

/-- The actual latest switch consumes a named counter at a read
less than two upper dwells ago. Its physical donor is the single
persistent rear site. -/
theorem debit (rear : Ten.nearSide B₀ x i y)
    (alive : ∀ u ∈ Set.Icc (a+4*H) t, j.present y u)
    (early : a+620*H ≤ u) (ut : u ≤ t) :
    ∃ w μ, a+H ≤ w ∧ w ≤ u ∧ u < w+2*H ∧ Control.reserve (j.data y w) 48 ∧
      badge (j.data y w) i μ ∧ debt (j.data x u) i μ < debt (j.data x w) i μ := by
  have low : a+2*H ≤ u :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans early
  obtain ⟨w,aw,wu,back,act⟩ := m.readBack low ut
  have limit : a+4*H+612*H ≤ w := by
    rw [←NNReal.coe_le_coe] at early ⊢
    rw [←NNReal.coe_lt_coe] at back
    push_cast at early back ⊢
    linarith [NNReal.coe_nonneg H]
  have start : a+H ≤ w := by
    refine le_trans ?_ limit
    rw [←NNReal.coe_le_coe]
    push_cast; linarith [NNReal.coe_nonneg H]
  have wt := wu.trans ut
  have day := And.intro aw wt
  have py := alive _ ⟨le_self_add.trans limit,wt⟩
  obtain ⟨_,z,nz,src,_,info⟩ := m.obtainOrder wu start ut act
  have eq := single rear nz (m.on day) py ((p.present _ _).mpr info.1.1)
  subst z
  have can : able ((j.inputAt x w).side i).2 i := by
    rw [src]
    exact ⟨info.1,info.2.1,m.announcedRear rear alive limit wt,info.2.2⟩
  obtain ⟨μ,what,charge⟩ := invoice act (m.dark _ day) (m.dark _ ⟨aw.trans wu,ut⟩)
    (fun _ live => m.behind day live) can
  obtain ⟨_,_,_,last⟩ := priorEffect m.late start
    (fun _ d => m.shield y (rearStrip (j:=j) rear) _ ⟨d.1,d.2.trans wt⟩)
    py (fun q => info.1.2 q.1)
  exact ⟨w,μ,start,wu,back,solid info,badgeOf m.wide last info.1 src what,charge⟩

end Shadow

end Traverse

end
end Gacs.Paper.Frontier
