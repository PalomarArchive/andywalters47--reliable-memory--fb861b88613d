module

public import Mine.LipLane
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

/-! §17.2. Heights along a whole ray, and the comparison of two rays that cross in a lane. -/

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

/-- A finite run of steps, each picked after the one before. -/
theorem chain_seq {α : Type} (P : ℕ → α → Prop) (R : ℕ → α → α → Prop) (n : ℕ) (s₀ : α) (h₀ : P 0 s₀)
    (step : ∀ i < n, ∀ s, P i s → ∃ s', P (i+1) s' ∧ R i s s') :
    ∃ f : ℕ → α, f 0 = s₀ ∧ (∀ i ≤ n, P i (f i)) ∧ ∀ i < n, R i (f i) (f (i+1)) := by
  let g (i : ℕ) (s : α) : α := if h : i < n ∧ P i s then (step i h.1 s h.2).choose else s
  let f (i : ℕ) : α := Nat.rec s₀ (fun i s => g i s) i
  have next (i : ℕ) (hi : i < n) (h : P i (f i)) : P (i+1) (f (i+1)) ∧ R i (f i) (f (i+1)) := by
    have e : f (i+1) = (step i hi (f i) h).choose := by
      change g i (f i) = _
      exact dite_eq_left ⟨hi,h⟩
    rw [e]; exact (step i hi (f i) h).choose_spec
  have all : ∀ i ≤ n, P i (f i) := by
    intro i
    induction i with
    | zero => intro _; exact h₀
    | succ i ih => intro hi; exact (next i (by omega) (ih (by omega))).1
  exact ⟨f,rfl,all,fun i hi => (next i hi (all i hi.le)).2⟩

theorem pin_zero {U q : ℤ} (pos : 0 < U) (lo : -(2*U) < 2*(q*U)) (hi : 2*(q*U) < 2*U) : q = 0 := by
  have a : q < 1 := by by_contra! h; nlinarith
  have b : -1 < q := by by_contra! h; nlinarith
  omega

variable {s : Level} {k : Bool} {D M N b b' v v' C C' : ℤ}

theorem Rank.member {z : Cell s} (h : Rank z D M b v) (m : z.kind = .member) :
    ∃ q : ℤ, v = axis z+2*(q*s.U) := by
  obtain ⟨q,e⟩ := lifts_differ (lift_self z) h.lift
  refine ⟨q,?_⟩
  rw [h.own m,axis,e]
  unfold height
  ring

theorem rank_self {z : Cell s} (m : z.kind = .member) : Rank z D M z.age.on (axis z) :=
  ⟨lift_self z,fun _ => rfl,fun n => absurd m n⟩

/-- A known pair of heights fixes the upper side of a bond. -/
theorem Bond.tight {x y : Cell s} (h : Bond k C N x y) (p : Rank x D M b v) (q : Rank y D' M' b' v')
    (lo : signed k v-1 ≤ signed k v') (hi : signed k v' ≤ signed k v+C') : Bond k C' N x y := by
  refine ⟨fun mx my a ha => ?_,h.left,h.right,h.near⟩
  obtain ⟨m,rfl⟩ := lifts_differ p.lift ha
  refine ⟨_,q.lift.shift m,?_⟩
  rw [p.own mx,q.own my] at lo hi
  unfold potential
  have e (z : Cell s) (a : ℤ) : height z (a+m*s.U) = height z a+2*(m*s.U) := by unfold height; ring
  rw [e,e]
  cases k <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true] at lo hi ⊢ <;>
    constructor <;> linarith

variable {p : Design} {d : ℝ} {j : Stage p d} {c m : ℕ → ℤ} {n i : ℕ} {r : Bool}
variable {a X E T t w σ β : Time} {e e' v₀ : ℤ}

theorem Rung.tight {x y : ℤ} (h : Rung j x y r k C t σ β) (p : Rank (spot j x t) D M b v)
    (q : Rank (spot j y σ) D' M' b' v') (lo : signed k v-1 ≤ signed k v')
    (hi : signed k v' ≤ signed k v+C') : Rung j x y r k C' t σ β :=
  { h with bond := h.bond.tight p q lo hi }

/-- The distance of the i-th column from the centre. -/
def spread (j : Stage p d) (m : ℕ → ℤ) (i : ℕ) : ℤ := |m i-center j.s|

/-- A ray that left height v₀ at the date w is at the i-th column at t. -/
structure Station (j : Stage p d) (c m : ℕ → ℤ) (n : ℕ) (r k : Bool) (w : Time) (v₀ : ℤ) (i : ℕ) (t : Time)
    (v e : ℤ) : Prop where
  drive : i < n → Drive j c n r k i t e
  nonneg : 0 ≤ e
  most : e ≤ j.s.U
  le : t ≤ w
  ago : w ≤ t+((2*i+3:ℕ):Time)*j.M.P.upper
  at_ : place (spot j (c i) t) = m i
  rank : ∃ b, Rank (spot j (c i) t) (spread j m i) (2*i) b v
  lo : signed k v₀-i ≤ signed k v
  up : signed k v ≤ signed k v₀+310+i+e

theorem place_dist {x : ℤ} {q : ℤ} (h : place (spot j x t) = q) (l : (spot j x t).kind = .member) :
    centerDist (spot j x t) = |q-center j.s| := by rw [member_dist l,h]

theorem Lane.side (L : Lane j c m n r a X E T) (hi : i < n) : |spread j m i-spread j m (i+1)| ≤ 1 := by
  unfold spread
  rw [L.seat i hi]
  exact dist_side r _

theorem Station.step (L : Lane j c m n r a X E T) (S : Station j c m n r k w v₀ i t v e) (hi : i < n)
    (big : 100000 ≤ j.s.U) (low : E+j.M.P.upper ≤ t) (wT : w ≤ T) :
    ∃ σ v' e', Station j c m n r k w v₀ (i+1) σ v' e' ∧ ∃ b C, Rung j (c i) (c (i+1)) r k C t σ b ∧
      1 ≤ C ∧ C ≤ 1+e'-e ∧ signed k v-1 ≤ signed k v' := by
  obtain ⟨σ,b,C,e',R,pl,dr,C1,C2,e0,e1⟩ := L.step (S.drive hi) hi S.nonneg S.most low (S.le.trans wT) S.at_
  obtain ⟨b₀,q⟩ := S.rank
  have sh := L.short
  obtain ⟨b₁,v',q',lo,up⟩ := R.bond.carry (D':=spread j m (i+1)) q (by norm_num) (by omega)
    (place_dist S.at_) (place_dist pl) (L.side hi) C1 (by omega)
  have s := R.seen
  refine ⟨σ,v',e',⟨dr,e0,e1,((s.call.lt.trans_le s.le).le).trans S.le,?_,pl,⟨b₁,?_⟩,?_,?_⟩,b,C,R,C1,C2,lo⟩
  · have f := s.short
    have g := S.ago
    rw [←NNReal.coe_lt_coe] at f
    rw [←NNReal.coe_le_coe] at g ⊢
    push_cast at f g ⊢
    linarith
  · exact q'.mono (by push_cast; omega)
  · have := S.lo; push_cast; omega
  have := S.up; push_cast; omega
end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.Station.step
