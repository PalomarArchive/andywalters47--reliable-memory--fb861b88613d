module

public import Mine.LipClash
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! §17.2. The two ends of a lane: the first column is never more than n above the last. The last rise of the
first column starts one ray, the last lowering of the last column starts another, and where they cross they
hold each other. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fifteen Nineteen Twenty Seventeen
open LipCount Chain
open Fourteen hiding potential height
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {c m : ℕ → ℤ} {n i : ℕ} {r k : Bool}
variable {a X E T t w z σ b : Time} {e v v₀ : ℤ}

/-- A paid correction by k at z, with its mark pointing into the lane. -/
structure Pulled (j : Stage p d) (x : ℤ) (r k : Bool) (z σ b : Time) : Prop where
  seen : Seen j x z σ b
  ok : Control.Gate.eligible (j.inputAt x σ) (Control.slots (j.inputAt x σ))
  mark : points (spot j x σ).frozen r
  sgn : (j.data x σ).raise = k

/-- A rise by march at z, with deep support behind the second column at v. -/
structure Marched (j : Stage p d) (c : ℕ → ℤ) (n : ℕ) (r : Bool) (T z v : Time) : Prop where
  before : v < z
  short : z < v+5*j.M.P.upper
  deep : n < ((j.data (c 1) v).depth r).val+1+1
  seen : axis (spot j (c 0) z) ≤ axis (spot j (c 1) v)+1
  calls : ∀ τ e, Call j (c 1) τ e → v ≤ e → τ < z → e ≤ T →
    axis (spot j (c 0) z) ≤ axis (spot j (c 1) e)+1

structure Ends (j : Stage p d) (c m : ℕ → ℤ) (n : ℕ) (r : Bool) (a X E T t : Time) : Prop where
  lane : Lane j c m n r a X E T
  big : 100000 ≤ j.s.U
  Xt : X ≤ t
  tT : t ≤ T
  drift₀ : ∀ s u, a ≤ s → s ≤ u → u ≤ T → u ≤ s+100*j.M.P.upper →
    |axis (spot j (c 0) u)-axis (spot j (c 0) s)| ≤ 302
  pair : ∀ s ∈ Set.Icc a T, |axis (spot j (c 0) s)-axis (spot j (c 1) s)| ≤ 1
  weak : ∀ s ∈ Set.Icc X t, |axis (spot j (c 0) s)-axis (spot j (c n) s)| ≤ 1000
  early : ∀ s ∈ Set.Icc X t, s ≤ X+76*j.M.P.upper → axis (spot j (c 0) s) ≤ axis (spot j (c n) X)+n
  rise : (∀ s ∈ Set.Icc X t, axis (spot j (c 0) t) ≤ axis (spot j (c 0) s)) ∨
    ∃ z, X < z ∧ z ≤ t ∧ (∀ s ∈ Set.Icc z t, axis (spot j (c 0) t) ≤ axis (spot j (c 0) s)) ∧
      (X+8*j.M.P.upper ≤ z → (∃ v, Marched j c n r T z v) ∨
        (X+84*j.M.P.upper ≤ z ∧ ∃ σ b, Pulled j (c 0) r true z σ b))
  fall : (∀ s ∈ Set.Icc X t, axis (spot j (c n) s) ≤ axis (spot j (c n) t)) ∨
    ∃ w, X+84*j.M.P.upper ≤ w ∧ w ≤ t ∧ (∀ s ∈ Set.Icc w t, axis (spot j (c n) s) ≤ axis (spot j (c n) t)) ∧
      ∃ σ b, Pulled j (c n) (!r) false w σ b

theorem Lane.pulled (L : Lane j c m n r a X E T) {σ b : Time} (P : Pulled j (c 0) r k z σ b)
    (hz : z ∈ Set.Icc a T) : Station j c m n r k z (axis (spot j (c 0) z)) 0 z (axis (spot j (c 0) z)) 0 := by
  have mem := L.run 0 (.inl rfl) z hz
  refine ⟨fun _ => .first rfl rfl σ b P.seen P.ok P.mark P.sgn,le_rfl,by positivity,le_rfl,le_self_add,?_,
    ⟨_,rank_self mem⟩,by simp,by simp⟩
  rw [(member_place (legal_spot j _ z) mem).2.2]
  exact L.addr 0 (.inl rfl) z hz

/-- Follow a ray until it meets the dates A or reaches the last column. -/
theorem Lane.descend (L : Lane j c m n r a X E T) (big : 100000 ≤ j.s.U) (zT : z ≤ T) (A : ℕ → Time)
    (Done : Prop) (low : ∀ i ≤ n, E+j.M.P.upper ≤ A i)
    (cross : ∀ i < n, ∀ t σ v v' e e' b C, A i < t → σ ≤ A (i+1) → Station j c m n r k z v₀ i t v e →
      Station j c m n r k z v₀ (i+1) σ v' e' → Rung j (c i) (c (i+1)) r k C t σ b → 1 ≤ C → C ≤ 1+e'-e →
      Done) : ∀ q i t v e, i+q = n → Station j c m n r k z v₀ i t v e → A i < t →
    Done ∨ ∃ β v e, Station j c m n r k z v₀ n β v e ∧ A n < β := by
  intro q
  induction q with
  | zero => intro i t v e h S l; obtain rfl : i = n := by omega
            exact .inr ⟨t,v,e,S,l⟩
  | succ q ih =>
    intro i t v e h S l
    obtain ⟨σ,v',e',S',b,C,R,C1,C2,_⟩ := S.step L (by omega) big ((low i (by omega)).trans l.le) zT
    rcases le_or_gt σ (A (i+1)) with met|on
    · exact .inl (cross i (by omega) t σ v v' e e' b C l met S S' R C1 C2)
    exact ih (i+1) σ v' e' (by omega) S' on

namespace Ends
variable (N : Ends j c m n r a X E T t)
include N

theorem aX : a ≤ X := le_self_add.trans N.lane.warm

theorem drifts {s u : Time} (hs : s ∈ Set.Icc a T) (hu : u ∈ Set.Icc a T) (h : u ≤ s+100*j.M.P.upper)
    (h' : s ≤ u+100*j.M.P.upper) : |axis (spot j (c 0) u)-axis (spot j (c 0) s)| ≤ 302 := by
  rcases le_total s u with l|l
  · exact N.drift₀ s u hs.1 l hu.2 h
  rw [abs_sub_comm]; exact N.drift₀ u s hu.1 l hs.2 h'

/-- The two ends at dates at most 100 dwells apart. -/
theorem across {s u : Time} (hs : s ∈ Set.Icc X t) (hu : u ∈ Set.Icc X t) (h : u ≤ s+100*j.M.P.upper)
    (h' : s ≤ u+100*j.M.P.upper) : |axis (spot j (c 0) u)-axis (spot j (c n) s)| ≤ 1302 := by
  have q := abs_le.mp (N.drifts ⟨N.aX.trans hs.1,hs.2.trans N.tT⟩ ⟨N.aX.trans hu.1,hu.2.trans N.tT⟩ h h')
  have w := abs_le.mp (N.weak s hs)
  rw [abs_le]; constructor <;> omega

theorem marched {v : Time} (M : Marched j c n r T z v) (av : a ≤ v) (zT : z ≤ T) :
    Station j c m n r true z (axis (spot j (c 0) z)) 1 v (axis (spot j (c 1) v)) j.s.U := by
  have on : laneRim n 1 := .inr (.inl rfl)
  have hv : v ∈ Set.Icc a T := ⟨av,M.before.le.trans zT⟩
  have mem := N.lane.run 1 on v hv
  have pr := abs_le.mp (N.pair v hv)
  have sh : z ≤ v+100*j.M.P.upper :=
    M.short.le.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) v)
  have dr := abs_le.mp (N.drift₀ v z av M.before.le zT sh)
  have se := M.seen
  refine ⟨fun _ => .deep le_rfl rfl (by rw [mem]; trivial) M.deep,by positivity,le_rfl,M.before.le,
    ?_,?_,⟨_,rank_self mem⟩,?_,?_⟩
  · simpa using M.short.le
  · rw [(member_place (legal_spot j _ v) mem).2.2]
    exact N.lane.addr 1 on v hv
  · simp only [signed,ite_true]; push_cast; omega
  simp only [signed,ite_true]; push_cast; omega

/-- A ray that arrives bounds the first column at its start. -/
theorem landing {β : Time} (S : Station j c m n r true z (axis (spot j (c 0) z)) n β v e) (Xβ : X ≤ β)
    (zt : z ≤ t) : axis (spot j (c 0) z) ≤ axis (spot j (c n) β)+n := by
  have sh := N.lane.short
  have hβ : β ∈ Set.Icc X t := ⟨Xβ,S.le.trans zt⟩
  have near : z ≤ β+100*j.M.P.upper := S.ago.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 2*n+3 ≤ 100)) zero_le) β)
  have ac := abs_le.mp (N.across hβ ⟨Xβ.trans S.le,zt⟩ near (S.le.trans le_self_add))
  have mem := N.lane.run n (.inr (.inr (.inr rfl))) β ⟨N.aX.trans Xβ,hβ.2.trans N.tT⟩
  obtain ⟨b,q⟩ := S.rank
  obtain ⟨y,hy⟩ := q.member mem
  have lo := S.lo
  have up := S.up
  have most := S.most
  have big := N.big
  simp only [signed,ite_true] at lo up
  have y0 : y = 0 := by apply pin_zero (U:=j.s.U) (by omega) <;> omega
  subst y0
  omega
end Ends
end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.Ends.landing
