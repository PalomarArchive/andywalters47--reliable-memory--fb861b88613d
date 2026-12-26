module

public import Mine.LipTrail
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

/-! §17.2. A full ray has its heights pinned by its two ends, and a second ray that crosses it is held
by those heights. -/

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
variable {a X E T t w σ β : Time} {e e' v v' v₀ : ℤ}

/-- A ray that ran from the first column to the last, with its heights known. -/
structure Rail (j : Stage p d) (c m : ℕ → ℤ) (n : ℕ) (r k : Bool) (w : Time) (v₀ : ℤ) (A : ℕ → Time)
    (h : ℕ → ℤ) : Prop where
  start : A 0 = w
  finish : h n = axis (spot j (c n) (A n))
  le : ∀ i ≤ n, A i ≤ w
  ago : ∀ i ≤ n, w ≤ A i+51*j.M.P.upper
  at_ : ∀ i ≤ n, place (spot j (c i) (A i)) = m i
  rank : ∀ i ≤ n, ∃ b, Rank (spot j (c i) (A i)) (spread j m i) 48 b (h i)
  lo : ∀ i ≤ n, signed k v₀-i ≤ signed k (h i)
  up : ∀ i ≤ n, signed k (h i) ≤ signed k v₀+2100
  rung : ∀ i < n, ∃ b, Rung j (c i) (c (i+1)) r k 2200 (A i) (A (i+1)) b

theorem Lane.rail (L : Lane j c m n r a X E T) (S : Station j c m n r k w v₀ 0 w v₀ 0)
    (big : 100000 ≤ j.s.U) (low : E+53*j.M.P.upper ≤ w) (wT : w ≤ T)
    (near : ∀ t ≤ w, w ≤ t+51*j.M.P.upper → |axis (spot j (c n) t)-v₀| ≤ 2000) :
    ∃ A h, Rail j c m n r k w v₀ A h := by
  have sh := L.short
  have ago {i : ℕ} {t : Time} (hi : i ≤ n) (h : w ≤ t+((2*i+3:ℕ):Time)*j.M.P.upper) :
      w ≤ t+51*j.M.P.upper :=
    h.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 2*i+3 ≤ 51))
      zero_le) t)
  obtain ⟨f,f0,all,go⟩ := chain_seq (α:=Time×ℤ×ℤ)
    (fun i q => Station j c m n r k w v₀ i q.1 q.2.1 q.2.2)
    (fun i q q' => ∃ b C, Rung j (c i) (c (i+1)) r k C q.1 q'.1 b ∧
      signed k q.2.1-1 ≤ signed k q'.2.1) n (w,v₀,0) S (by
    rintro i hi ⟨t,v,e⟩ Q
    have g := ago hi.le Q.ago
    have low' : E+j.M.P.upper ≤ t := by
      rw [←NNReal.coe_le_coe] at low g ⊢
      push_cast at low g ⊢
      linarith [j.M.P.upper.coe_nonneg]
    obtain ⟨σ,v',e',Q',b,C,R,_,_,l⟩ := Q.step L hi big low' wT
    exact ⟨(σ,v',e'),Q',b,C,R,l⟩)
  have Qn := all n le_rfl
  have mem : (spot j (c n) (f n).1).kind = .member := by
    refine L.run n (.inr (.inr (.inr rfl))) _ ⟨?_,Qn.le.trans wT⟩
    have g := ago le_rfl Qn.ago
    have s := L.startE
    rw [←NNReal.coe_le_coe] at low g s ⊢
    push_cast at low g s ⊢
    linarith [j.M.P.upper.coe_nonneg]
  obtain ⟨b,q⟩ := Qn.rank
  obtain ⟨z,hz⟩ := q.member mem
  have nr := abs_le.mp (near _ Qn.le (ago le_rfl Qn.ago))
  have lo := Qn.lo
  have up := Qn.up
  have most := Qn.most
  have pos : (0:ℤ) < j.s.U := by omega
  have z0 : z = 0 := by
    apply pin_zero pos <;> cases k <;>
      simp only [signed,Bool.false_eq_true,ite_false,ite_true] at lo up <;> omega
  subst z0
  have hz : (f n).2.1 = axis (spot j (c n) (f n).1) := by omega
  have down : ∀ q i, i+q = n → signed k (f i).2.1 ≤ signed k (f n).2.1+q := by
    intro q
    induction q with
    | zero => intro i hi; obtain rfl : i = n := by omega
              simp
    | succ q ih =>
      intro i hi
      obtain ⟨_,_,_,l⟩ := go i (by omega)
      have := ih (i+1) (by omega)
      push_cast; omega
  have top (i : ℕ) (hi : i ≤ n) : signed k (f i).2.1 ≤ signed k v₀+2100 := by
    have := down (n-i) i (by omega)
    rw [hz] at this
    cases k <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true] at this ⊢ <;> omega
  refine ⟨fun i => (f i).1,fun i => (f i).2.1,by simp only [f0],hz,fun i hi => (all i hi).le,
    fun i hi => ago hi (all i hi).ago,fun i hi => (all i hi).at_,fun i hi => ?_,fun i hi => (all i hi).lo,top,
    fun i hi => ?_⟩
  · obtain ⟨b,q⟩ := (all i hi).rank
    exact ⟨b,q.mono (by omega)⟩
  obtain ⟨b,C,R,l⟩ := go i hi
  obtain ⟨b₁,q₁⟩ := (all i hi.le).rank
  obtain ⟨b₂,q₂⟩ := (all (i+1) hi).rank
  have l₁ := (all i hi.le).lo
  have l₂ := top (i+1) hi
  exact ⟨b,R.tight q₁ q₂ l (by omega)⟩

/-- Where a ray crosses a rail that runs against it, its start is held by the height of the rail. -/
theorem Lane.clash (L : Lane j c m n r a X E T) (S : Station j c m n r k w v₀ i t v e) (hi : i < n)
    (big : 100000 ≤ j.s.U) (S' : Station j c m n r k w v₀ (i+1) σ v' e') {C : ℤ} {b b' : Time}
    (R : Rung j (c i) (c (i+1)) r k C t σ b) (C1 : 1 ≤ C) (C2 : C ≤ 1+e'-e)
    {α ω : Time} {h : ℤ} (R' : Rung j (c (i+1)) (c i) (!r) (!k) 2200 ω α b')
    (at_ : place (spot j (c (i+1)) ω) = m (i+1))
    (rank : ∃ b, Rank (spot j (c (i+1)) ω) (spread j m (i+1)) 48 b h) (gap : |h-v₀| ≤ 5000)
    (αt : α < t) (σω : σ ≤ ω) (lo : E+2*j.M.P.upper ≤ σ) (lo' : E+2*j.M.P.upper ≤ α)
    (tT : t ≤ T) (ωT : ω ≤ T) : signed k v₀-(i+1) ≤ signed k h := by
  have pos := pos_high j
  have sh := L.short
  have aE : a ≤ E := le_self_add.trans L.startE
  have E0 : 0 < E := lt_of_lt_of_le (mul_pos (by norm_num) pos) (le_add_self.trans L.startE)
  have P : Pair j (c i) (c (i+1)) r (E+j.M.P.upper) T := by
    refine ⟨L.next i hi,L.back i hi,lt_add_of_pos_left _ E0,?_,?_⟩
    · exact fun u hu => L.tests i hi.le u ⟨le_self_add.trans hu.1,hu.2⟩
    exact fun u hu => L.tests (i+1) hi u ⟨le_self_add.trans hu.1,hu.2⟩
  have two : E+j.M.P.upper+j.M.P.upper = E+2*j.M.P.upper := by rw [two_mul,add_assoc]
  have B := cross P R R' (L.slow hi.le aE) (L.slow hi aE) (by rw [two]; exact lo) (by rw [two]; exact lo')
    αt.le σω tT ωT (fun x y => by rw [place_dist S.at_ x,place_dist at_ y]; exact L.side hi) C1 (by norm_num)
  obtain ⟨b₀,q⟩ := S.rank
  obtain ⟨b₁,v₁,q₁,l,u⟩ := B.carry (D':=spread j m (i+1)) q (by norm_num) (by omega) (place_dist S.at_)
    (place_dist at_) (L.side hi) (by omega) (by omega)
  obtain ⟨b₂,q₂⟩ := rank
  obtain ⟨z,hz⟩ := q₁.turns q₂
  have s₁ := S.lo
  have s₂ := S.up
  have s₃ := S'.most
  have gap := abs_le.mp gap
  have pos : (0:ℤ) < j.s.U := by omega
  have z0 : z = 0 := by
    apply pin_zero pos <;> cases k <;>
      simp only [signed,Bool.false_eq_true,ite_false,ite_true] at l u s₁ s₂ <;> omega
  subst z0
  have : h = v₁ := by omega
  rw [this]; omega
end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.Lane.rail
#print axioms Gacs.Paper.Frontier.Stage.Lane.clash
