module

public import Race.Cutter
public import Race.Link

/-! §21.11. The runs of the homes in a window obey the laws on who cuts whom. Sites are measured in cells, dates in units of
R/8 calls. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control _root_.Gacs.Paper.Race
open Ten (Input)
variable {g : Goal} {e : Round g} {c : ℤ} {i k l m : Address e.j.s} {r : Bool} {a b t u v w T : Time}

/-- The unit of time. -/
def unit (e : Round g) : ℝ := (e.j.s.plan.R:ℝ)*(e.j.s.high:ℝ)/8

theorem unit_pos (e : Round g) : 0 < unit e := by
  have H := high_one e
  have R : (400000000:ℝ) ≤ e.j.s.plan.R := by exact_mod_cast huge g
  rify at H
  unfold unit; positivity

/-- A date in units, as a time. -/
def clockOf (e : Round g) (t : ℝ) : Time := Real.toNNReal (t*unit e)

theorem clockOf_mono (e : Round g) {s t : ℝ} (h : s ≤ t) : clockOf e s ≤ clockOf e t :=
  Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_right h (unit_pos e).le)

theorem clockOf_nat (e : Round g) (n : ℕ) : clockOf e (n/unit e) = n := by
  unfold clockOf
  rw [div_mul_cancel₀ _ (unit_pos e).ne']
  exact Real.toNNReal_natCast n

theorem clockOf_coe (e : Round g) {t : ℝ} (h : 0 ≤ t) : ((clockOf e t:Time):ℝ) = t*unit e :=
  Real.coe_toNNReal _ (mul_nonneg h (unit_pos e).le)

def homes (e : Round g) : Follow.Homes (Run e) where
  real _ := True
  site j := (j.L.c:ℝ)/e.j.s.B
  reach j := armOf e j.size+1
  dig j := 2*sizeRank j.size
  bit j := j.bit
  start j := j.n/unit e
  stop j := j.stop/unit e
  lost j t := ¬j.L.sound (clockOf e t)

/-- The places which count: homes there, and those which touch them, lie in the window. -/
def central (e : Round g) (s : ℝ) : Prop := |s*e.j.s.B - e.x| ≤ 63*(big (installed g).plan e.j.n:ℝ)

theorem Run.size_pos (seed : Seeded) (j : Run e) : 1 ≤ j.size := by
  obtain ⟨v,p,_⟩ := j.seen seed
  exact p.pos.trans p.lo

theorem size_lt (n : ℕ) : (n:ℝ)+1 ≤ 2^(2*sizeRank n) := by
  have := sizeRank_le.mp (le_refl (sizeRank n))
  rw [pow_mul]
  norm_num
  exact_mod_cast this

theorem lt_size {n : ℕ} (pos : 1 ≤ n) : (2:ℝ)^(2*sizeRank n) ≤ 4*n := by
  have hs : sizeRank n ≠ 0 := by
    intro z
    have := sizeRank_le.mp z.le
    rw [pow_zero] at this; omega
  obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero hs
  have : ¬sizeRank n ≤ s := by omega
  rw [sizeRank_le] at this
  rw [hs,Nat.succ_eq_add_one,pow_mul,pow_succ]
  norm_num
  have : (4:ℝ)^s ≤ n := by exact_mod_cast not_lt.mp this
  linarith

/-- §21.11, all laws. -/
theorem laws (seed : Seeded) {T₁ : ℝ} (cap : T₁*unit e + 12288*(e.j.s.Q:ℝ)*(e.j.s.high:ℝ) ≤ (e.stop:ℝ)) :
    Follow.Laws (homes e) 1200 (central e) 0 T₁ := by
  have K := unit_pos e
  have H := high_one e
  have H' : (1:ℝ) ≤ e.j.s.high := by exact_mod_cast H
  have R0 : (400000000:ℝ) ≤ e.j.s.plan.R := by exact_mod_cast huge g
  have B0 : (0:ℝ) < e.j.s.B := by exact_mod_cast (limits e.j.s).2.1
  have U : ((upper e.j.s.plan.R e.j.n:ℕ):ℝ) = (e.j.s.high:ℝ) := rfl
  have capAt {t : ℝ} (h : t ≤ T₁) (t0 : 0 ≤ t) : clockOf e t + 12288*(e.j.s.Q:Time)*e.j.s.high ≤ e.stop := by
    rw [←NNReal.coe_le_coe]
    push_cast
    rw [clockOf_coe e t0]
    have := mul_le_mul_of_nonneg_right h K.le
    linarith
  -- a piece of time W in calls, against units
  have scale (s : ℝ) : s*unit e = s*(e.j.s.plan.R*e.j.s.high)/8 := by unfold unit; ring
  have RH : (0:ℝ) < e.j.s.plan.R*e.j.s.high := by positivity
  refine ⟨fun j _ => ⟨?_,(add_le_add_left (Nat.cast_le.mpr (armOf_le j.size)) 1).trans (size_lt j.size)⟩,fun j _ => ?_,fun j _ => ?_,fun j _ ins _ t lo hi tT gone => ?_,fun j _ _ _ hi ok => ?_⟩
  · change (0:ℝ) ≤ armOf e j.size+1; positivity
  · change (2:ℝ)^(2*sizeRank j.size) ≤ j.stop/unit e - j.n/unit e
    rw [←sub_div,le_div_iff₀ K,scale]
    have := (j.spans seed).1
    have : 2*(j.n:ℝ) + e.j.s.plan.R*j.size*e.j.s.high ≤ 2*j.stop := by rw [←U]; exact_mod_cast this
    have := mul_le_mul_of_nonneg_right (lt_size (j.size_pos seed)) RH.le
    nlinarith
  · change j.stop/unit e - j.n/unit e ≤ ((1200:ℕ):ℝ)*(2:ℝ)^(2*sizeRank j.size)
    rw [←sub_div,div_le_iff₀ K,scale]
    have := (j.spans seed).2
    unfold Run.most at this
    have : (j.stop:ℝ) ≤ j.n + 150*(e.j.s.plan.R*j.size)*e.j.s.high := by rw [←U]; exact_mod_cast this
    have := mul_le_mul_of_nonneg_right (size_lt j.size) RH.le
    push_cast
    nlinarith
  · have t0 : 0 ≤ t := le_trans (div_nonneg (Nat.cast_nonneg _) K.le) lo
    have nt : (j.n:Time) ≤ clockOf e t := by rw [←clockOf_nat e j.n]; exact clockOf_mono e lo
    have ts : clockOf e t ≤ j.stop := by rw [←clockOf_nat e j.stop]; exact clockOf_mono e hi
    have mid : |j.L.c - e.x| ≤ 63*big (installed g).plan e.j.n := by
      change |(j.L.c:ℝ)/e.j.s.B*e.j.s.B - e.x| ≤ _ at ins
      rw [div_mul_cancel₀ _ B0.ne'] at ins
      exact_mod_cast ins
    obtain ⟨l,n,le,jn,ln,room,dist,above⟩ := Run.cut seed nt ts (capAt tT t0) mid gone
    have le' : ((n+1:ℕ):ℝ) ≤ t*unit e := by
      rw [←clockOf_coe e t0]; exact_mod_cast le
    refine ⟨l,((n+1:ℕ):ℝ)/unit e,trivial,(div_le_iff₀ K).mpr le',?_,?_,?_,?_,.inr ⟨?_,?_⟩⟩
    · have : (j.n:ℝ)/unit e ≤ ((n+1:ℕ):ℝ)/unit e := div_le_div_of_nonneg_right (Nat.cast_le.mpr jn.le) K.le
      exact this.trans (le_add_of_nonneg_right (by positivity))
    · exact div_le_div_of_nonneg_right (by exact_mod_cast ln) K.le
    · change _ + (2:ℝ)^(2*sizeRank l.size) ≤ (l.stop:ℝ)/unit e
      rw [le_div_iff₀ K,add_mul,div_mul_cancel₀ _ K.ne',scale]
      have : 2*((n+1:ℕ):ℝ) + (e.j.s.plan.R*l.size)*e.j.s.high ≤ 2*l.stop := by exact_mod_cast room
      have := mul_le_mul_of_nonneg_right (lt_size (l.size_pos seed)) RH.le
      nlinarith
    · change |(j.L.c:ℝ)/e.j.s.B - (l.L.c:ℝ)/e.j.s.B| ≤ (armOf e j.size+1:ℝ)+(armOf e l.size+1)
      rw [←sub_div,abs_div,abs_of_pos B0,div_le_iff₀ B0]
      have : |(j.L.c:ℝ)-l.L.c| ≤ ((armOf e j.size:ℝ)+armOf e l.size+2)*e.j.s.B := by exact_mod_cast dist
      linarith
    · exact div_lt_div_of_pos_right (Nat.cast_lt.mpr jn) K
    · change 2*sizeRank j.size < 2*sizeRank l.size ∨ 2*sizeRank j.size = 2*sizeRank l.size ∧ j.bit = false ∧ l.bit = true
      rcases above with h|⟨h,x⟩
      · left; omega
      · exact .inr ⟨by rw [h],x⟩
  · have s0 : 0 ≤ (homes e).stop j := div_nonneg (Nat.cast_nonneg _) K.le
    have cap' := capAt hi s0
    have at' : clockOf e ((homes e).stop j) = j.stop := clockOf_nat e j.stop
    rw [at'] at cap'
    have ok : j.L.sound j.stop := by
      have := not_not.mp ok
      rwa [at'] at this
    obtain ⟨l,same,n,_,more,_⟩ := j.goes seed (le_self_add.trans cap') ok
    refine ⟨l,trivial,?_,?_,?_,not_not.mpr ?_⟩
    · change (l.L.c:ℝ)/_ = (j.L.c:ℝ)/_; rw [same]
    · change (l.n:ℝ)/_ = (j.stop:ℝ)/_; rw [n]
    · exact Nat.mul_le_mul_left 2 (sizeRank_mono more)
    · change l.L.sound (clockOf e (l.n/unit e))
      rw [clockOf_nat]; exact l.ok

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.laws
