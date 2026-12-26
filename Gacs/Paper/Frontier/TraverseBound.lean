module

public import Gacs.Paper.Frontier.TraverseDebit

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal Control
noncomputable section

namespace Traverse
open Control Stage
set_option maxHeartbeats 820000
variable {s : Level} {c : Ten.Input (S s)} {d : D s} {e : Edit s} {i : Bool}

theorem feeCap (v : D s) (i : Bool) (μ : Option Bool) : debt v i μ < 450000000 := by
  have k : ∀ {p : ℕ}, p+1 < 450000000 → ∀ d : Counter p, remain d < 450000000 := by
    intro p h d
    have := d.isLt
    unfold remain;split <;> omega
  cases μ with
  | none => exact k (by decide : p₁+1 < 450000000) _
  | some => exact k (by decide : Gap15.growDelay+1 < 450000000) _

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

/-- A read can be up to two dwells old. Induct back through the
actual reads, comparing only successive order types. Delays cannot
be alternated to restart either counter. -/
theorem total (rear : Ten.nearSide B₀ x i y)
    (alive : ∀ u ∈ Set.Icc (a+4*H) t, j.present y u)
    (k : ℕ) (first : a+620*H+(k:Time)*(2*H) ≤ u) (ut : u ≤ t) :
    ∃ w μ, a+H ≤ w ∧ w ≤ u ∧ u < w+2*H ∧ Control.reserve (j.data y w) 48 ∧
      badge (j.data y w) i μ ∧ debt (j.data x u) i μ+k < 450000000 := by
  induction k generalizing u with
  | zero =>
    obtain ⟨v,μ,av,vu,uv,cap,ok,_⟩ := m.debit rear alive (le_self_add.trans first) ut
    exact ⟨v,μ,av,vu,uv,cap,ok,feeCap _ _ _⟩
  | succ k ih =>
    obtain ⟨v,μ,av,vu,uv,cap,ok,charge⟩ := m.debit rear alive (le_self_add.trans first) ut
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at first
    have low := (lt_of_add_lt_add_right (first.trans_lt uv)).le
    obtain ⟨r,ν,ar,rv,vr,pay,g,small⟩ := ih low (vu.trans ut)
    have eq := m.sameOrder rear ar rv vr.le (vu.trans ut) pay g ok
    subst ν
    exact ⟨v,μ,av,vu,uv,cap,ok,by omega⟩

theorem limit (long : a+900001000*H ≤ t) : False := by
  have room : a+4*H ≤ t :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans long
  obtain ⟨y,n,s⟩ := m.same room
  have bound : a+620*H+((450000000:ℕ):Time)*(2*H) ≤ t := by
    refine le_trans ?_ long
    rw [←NNReal.coe_le_coe]
    push_cast;linarith [NNReal.coe_nonneg H]
  obtain ⟨_,_,_,_,_,_,_,bad⟩ := m.total n s 450000000 bound le_rfl
  omega
end Shadow

theorem old : OldGoal := by
  intro p δ j big x i a t late span paid run
  by_cases on : encounter j x i a t
  · exact Or.inl on
  right
  refine ⟨a+612*j.M.P.upper,le_rfl,?_,?_⟩
  · refine le_trans ?_ span
    rw [←NNReal.coe_le_coe]
    push_cast;linarith [NNReal.coe_nonneg j.M.P.upper]
  intro b ab limit
  have high : b+900001000*j.M.P.upper+5*j.M.P.upper ≤ t := by
    refine le_trans ?_ span
    rw [←NNReal.coe_le_coe] at limit ⊢
    push_cast at limit ⊢
    linarith [NNReal.coe_nonneg j.M.P.upper]
  have bt : b+900001000*j.M.P.upper ≤ t := le_self_add.trans high
  have beginAt : a ≤ b := le_self_add.trans ab
  have cell := (p.present j.n _).mp (run b ⟨beginAt,le_self_add.trans bt⟩)
  refine ⟨cell,fun dark => ?_⟩
  have wide : Gap15.funded j.s :=
    Gap15.affordable (le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) big)
  have inside : Shadow j x (!i) b (b+900001000*j.M.P.upper) := by
    refine ⟨wide,late.trans_le beginAt,paid.sub beginAt bt,?_,?_⟩
    · intro u d
      exact latentTail wide late paid run on ab d.1 ((add_le_add_left d.2 _).trans high) dark
    rw [Bool.not_not]
    rintro ⟨u,day,hit⟩
    exact on ⟨u,⟨beginAt.trans day.1,day.2.trans bt⟩,hit⟩
  exact inside.limit le_rfl

end Traverse

end
end Gacs.Paper.Frontier
