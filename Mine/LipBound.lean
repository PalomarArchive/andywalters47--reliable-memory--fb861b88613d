module

public import Mine.LipEnds

/-! §17.2. The bound for the two ends of a lane. -/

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
namespace Ends
variable (N : Ends j c m n r a X E T t)
include N

/-- A late rise of the first column is held by the last column, when no lowering is in the way. -/
theorem free (zt : z ≤ t) (late : X+76*j.M.P.upper < z)
    (head : (∃ v, Marched j c n r T z v) ∨ (X+84*j.M.P.upper ≤ z ∧ ∃ σ b, Pulled j (c 0) r true z σ b)) :
    ∃ β ∈ Set.Icc X t, axis (spot j (c 0) z) ≤ axis (spot j (c n) β)+n := by
  have L := N.lane
  have long := L.long
  have sh := L.short
  have zT := zt.trans N.tT
  have br := L.brief
  have or := L.order
  have Hn := j.M.P.upper.coe_nonneg
  have low : ∀ i ≤ n, E+j.M.P.upper ≤ (fun _ : ℕ => E+2*j.M.P.upper) i := by
    intro _ _
    exact add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num)) E
  have cross : ∀ i < n, ∀ t σ v v' e e' b C, (fun _ : ℕ => E+2*j.M.P.upper) i < t →
      σ ≤ (fun _ : ℕ => E+2*j.M.P.upper) (i+1) →
      Station j c m n r true z (axis (spot j (c 0) z)) i t v e →
      Station j c m n r true z (axis (spot j (c 0) z)) (i+1) σ v' e' →
      Rung j (c i) (c (i+1)) r true C t σ b → 1 ≤ C → C ≤ 1+e'-e → False := by
    intro i hi t σ v v' e e' b C _ l _ S' _ _ _
    have g : z ≤ σ+51*j.M.P.upper := S'.ago.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 2*(i+1)+3 ≤ 51)) zero_le) σ)
    rw [←NNReal.coe_lt_coe] at late
    rw [←NNReal.coe_le_coe] at g l br
    push_cast at late g l br
    linarith
  have done {i : ℕ} {s : Time} {v e : ℤ} (hi : i ≤ n)
      (S : Station j c m n r true z (axis (spot j (c 0) z)) i s v e) (hs : E+2*j.M.P.upper < s) :
      ∃ β ∈ Set.Icc X t, axis (spot j (c 0) z) ≤ axis (spot j (c n) β)+n := by
    rcases L.descend N.big zT _ False low cross (n-i) i s v e (by omega) S hs with no|⟨β,v,e,S,h⟩
    · exact no.elim
    have Xβ : X ≤ β := or.trans (le_self_add.trans h.le)
    exact ⟨β,⟨Xβ,S.le.trans zt⟩,N.landing S Xβ zt⟩
  rcases head with ⟨v,M⟩|⟨far,σ,b,P⟩
  · have hv : E+2*j.M.P.upper < v := by
      have q := M.short
      rw [←NNReal.coe_lt_coe] at late q ⊢
      rw [←NNReal.coe_le_coe] at br
      push_cast at late q br ⊢
      linarith
    exact done (by omega) (N.marched M ((N.aX.trans or).trans (le_self_add.trans hv.le)) zT) hv
  have hz : E+2*j.M.P.upper < z := by
    rw [←NNReal.coe_lt_coe] at late ⊢
    rw [←NNReal.coe_le_coe] at br
    push_cast at late br ⊢
    linarith
  exact done (Nat.zero_le _) (L.pulled P ⟨(N.aX.trans or).trans (le_self_add.trans hz.le),zT⟩) hz

theorem bound : axis (spot j (c 0) t) ≤ axis (spot j (c n) t)+n := by
  have L := N.lane
  have long := L.long
  have sh := L.short
  have br := L.brief
  have or := L.order
  have big := N.big
  have Hn := j.M.P.upper.coe_nonneg
  have startE := L.startE
  rcases N.fall with calm|⟨w,late,wt,after,σ,b,P⟩
  · rcases N.rise with none|⟨z,Xz,zt,stay,head⟩
    · have h₁ := none X ⟨le_rfl,N.Xt⟩
      have h₂ := N.early X ⟨le_rfl,N.Xt⟩ le_self_add
      have h₃ := calm X ⟨le_rfl,N.Xt⟩
      omega
    have h₁ := stay z ⟨le_rfl,zt⟩
    rcases le_or_gt z (X+76*j.M.P.upper) with soon|on
    · have h₂ := N.early z ⟨Xz.le,zt⟩ soon
      have h₃ := calm X ⟨le_rfl,N.Xt⟩
      omega
    obtain ⟨β,hβ,h₂⟩ := N.free zt on (head (le_trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (by norm_num) zero_le) X) on.le))
    have h₃ := calm β hβ
    omega
  have wT := wt.trans N.tT
  have Xw : X ≤ w := le_self_add.trans late
  have w₀ := after w ⟨le_rfl,wt⟩
  have F := L.flip
  have ac {u : Time} (hu : u ∈ Set.Icc X t) (h : u ≤ w+100*j.M.P.upper) (h' : w ≤ u+100*j.M.P.upper) :=
    abs_le.mp (N.across ⟨Xw,wt⟩ hu h h')
  have P' : Pulled j ((fun i => c (n-i)) 0) (!r) false w σ b := P
  have S₀ := F.pulled P' ⟨N.aX.trans Xw,wT⟩
  change Station j _ _ n (!r) false w (axis (spot j (c n) w)) 0 w (axis (spot j (c n) w)) 0 at S₀
  have lowW : E+53*j.M.P.upper ≤ w := by
    rw [←NNReal.coe_le_coe] at late br ⊢
    push_cast at late br ⊢
    linarith
  obtain ⟨A,h,R⟩ := F.rail S₀ big lowW wT (by
    intro u uw hu
    rw [Nat.sub_self]
    have Xu : X ≤ u := by
      rw [←NNReal.coe_le_coe] at late hu ⊢
      push_cast at late hu ⊢
      linarith
    have := ac ⟨Xu,uw.trans wt⟩ (uw.trans le_self_add) (hu.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (by norm_num) zero_le) u))
    rw [abs_le]; constructor <;> omega)
  have lowA (i : ℕ) (hi : i ≤ n) : E+2*j.M.P.upper ≤ A i := by
    have g := R.ago i hi
    rw [←NNReal.coe_le_coe] at late br g ⊢
    push_cast at late br g ⊢
    linarith
  have XA (i : ℕ) (hi : i ≤ n) : X ≤ A i := or.trans (le_self_add.trans (lowA i hi))
  have hn : h n = axis (spot j (c 0) (A n)) := by
    have := R.finish
    change _ = axis (spot j (c (n-n)) _) at this
    rwa [Nat.sub_self] at this
  have full : axis (spot j (c 0) (A n)) ≤ axis (spot j (c n) w)+n := by
    have := R.lo n le_rfl
    simp only [signed,Bool.false_eq_true,ite_false] at this
    omega
  have atA := (R.le n le_rfl).trans wt
  rcases N.rise with none|⟨z,Xz,zt,stay,head⟩
  · have := none (A n) ⟨XA n le_rfl,atA⟩
    omega
  have h₁ := stay z ⟨le_rfl,zt⟩
  rcases le_or_gt z (A n) with old|new
  · have := stay (A n) ⟨old,atA⟩
    omega
  have zT := zt.trans N.tT
  suffices goal : axis (spot j (c 0) z) ≤ axis (spot j (c n) t)+n by omega
  -- the height of the rail at a column, against the start of the rise
  have held (i : ℕ) (hi : i < n) (wz : z ≤ w+100*j.M.P.upper) :
      |h (n-(i+1))-axis (spot j (c 0) z)| ≤ 5000 ∧
        h (n-(i+1)) ≤ axis (spot j (c n) w)+(n-(i+1)) := by
    have l := R.lo (n-(i+1)) (by omega)
    have u := R.up (n-(i+1)) (by omega)
    simp only [signed,Bool.false_eq_true,ite_false] at l u
    have g := (R.ago n le_rfl).trans (add_le_add_left new.le _)
    have q := ac ⟨Xz.le,zt⟩ wz (g.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (by norm_num) zero_le) z))
    have cast : ((n-(i+1):ℕ):ℤ) = n-(i+1) := by omega
    rw [cast] at l
    rw [abs_le]; constructor
    · constructor <;> omega
    omega
  have cross : ∀ i < n, ∀ s σ v v' e e' b C, (fun i => A (n-i)) i < s → σ ≤ (fun i => A (n-i)) (i+1) →
      Station j c m n r true z (axis (spot j (c 0) z)) i s v e →
      Station j c m n r true z (axis (spot j (c 0) z)) (i+1) σ v' e' →
      Rung j (c i) (c (i+1)) r true C s σ b → 1 ≤ C → C ≤ 1+e'-e →
      axis (spot j (c 0) z) ≤ axis (spot j (c n) t)+n := by
    intro i hi s σ v v' e e' b C As σA S S' Q C1 C2
    have As : A (n-i) < s := As
    have σA : σ ≤ A (n-(i+1)) := σA
    obtain ⟨b',R'⟩ := R.rung (n-(i+1)) (by omega)
    have pl := R.at_ (n-(i+1)) (by omega)
    have rk := R.rank (n-(i+1)) (by omega)
    simp only [spread] at rk
    simp only [show n-(i+1)+1 = n-i by omega,show n-(n-(i+1)) = i+1 by omega,
      show n-(n-i) = i by omega] at R' pl rk
    have near : z ≤ w+100*j.M.P.upper := by
      refine S'.ago.trans ?_
      refine add_le_add (σA.trans (R.le _ (by omega))) ?_
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 2*(i+1)+3 ≤ 100)) zero_le
    obtain ⟨g₁,g₂⟩ := held i hi near
    have lowσ : E+2*j.M.P.upper ≤ σ := by
      have q := Q.seen.short
      have g := R.ago (n-i) (by omega)
      rw [←NNReal.coe_lt_coe] at q As
      rw [←NNReal.coe_le_coe] at late br g ⊢
      push_cast at late br g q ⊢
      linarith
    have := L.clash S hi big S' Q C1 C2 R' pl rk g₁ As σA lowσ (lowA _ (by omega)) (S.le.trans zT)
      ((R.le _ (by omega)).trans wT)
    simp only [signed,ite_true] at this
    omega
  have finish {i : ℕ} {s : Time} {v e : ℤ} (hi : i ≤ n)
      (S : Station j c m n r true z (axis (spot j (c 0) z)) i s v e) (hs : A (n-i) < s) :
      axis (spot j (c 0) z) ≤ axis (spot j (c n) t)+n := by
    rcases L.descend big zT (fun i => A (n-i)) _ (fun i _ => le_trans (add_le_add_right
      (le_mul_of_one_le_left zero_le (by norm_num)) E) (lowA (n-i) (by omega))) cross (n-i) i s v e
      (by omega) S hs with ok|⟨β,v,e,S,g⟩
    · exact ok
    have wβ : w < β := by
      have g : A (n-n) < β := g
      rwa [Nat.sub_self,R.start] at g
    have Xβ := Xw.trans wβ.le
    have := N.landing S Xβ zt
    have := after β ⟨wβ.le,S.le.trans zt⟩
    omega
  have lz : X+8*j.M.P.upper ≤ z := by
    have g := R.ago n le_rfl
    rw [←NNReal.coe_lt_coe] at new
    rw [←NNReal.coe_le_coe] at late g ⊢
    push_cast at late g ⊢
    linarith
  rcases head lz with ⟨v,M⟩|⟨_,σ,b,Q⟩
  swap
  · exact finish (Nat.zero_le _) (L.pulled Q ⟨N.aX.trans Xz.le,zT⟩) new
  have Xv : X ≤ v := by
    have q := M.short
    rw [←NNReal.coe_lt_coe] at q
    rw [←NNReal.coe_le_coe] at lz ⊢
    push_cast at lz q ⊢
    linarith
  rcases lt_or_ge (A (n-1)) v with above|met
  · exact finish (by omega) (N.marched M (N.aX.trans Xv) zT) above
  -- the rise meets the rail at the second column
  obtain ⟨b',R'⟩ := R.rung (n-1) (by omega)
  have rk := R.rank (n-1) (by omega)
  simp only [show n-1+1 = n by omega,show n-(n-1) = 1 by omega,Nat.sub_self] at R' rk
  have hA : A (n-1) ∈ Set.Icc X t := ⟨XA _ (by omega),(R.le _ (by omega)).trans wt⟩
  have hA' : A (n-1) ∈ Set.Icc a T := ⟨N.aX.trans hA.1,hA.2.trans N.tT⟩
  have q := R'.seen
  have eq : spot j (c 1) (A (n-1)) = spot j (c 1) b' := spot_congr q.same
  have one : axis (spot j (c 0) z) ≤ axis (spot j (c 1) (A (n-1)))+1 := by
    rw [eq]
    rcases le_total v b' with l|l
    · exact M.calls _ _ q.call l new (q.le.trans hA'.2)
    rw [←spot_congr (q.rest v l met)]; exact M.seen
  have near : z ≤ w+100*j.M.P.upper := M.short.le.trans (add_le_add (met.trans (R.le _ (by omega)))
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le))
  have g := held 0 (by omega) near
  simp only [zero_add,Nat.cast_zero] at g
  obtain ⟨g₁,g₂⟩ := g
  have g₁ := abs_le.mp g₁
  obtain ⟨b₀,q₀⟩ := rk
  obtain ⟨y,hy⟩ := q₀.member (L.run 1 (.inr (.inl rfl)) _ hA')
  have pr := abs_le.mp (N.pair _ hA')
  have dr := abs_le.mp (N.drifts (s:=z) ⟨N.aX.trans Xz.le,zT⟩ hA' (by
    refine ((R.le _ (by omega)).trans (R.ago n le_rfl)).trans (add_le_add new.le ?_)
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le) (M.short.le.trans (add_le_add met
      (mul_le_mul_of_nonneg_right (by norm_num) zero_le))))
  have y0 : y = 0 := by apply pin_zero (U:=j.s.U) (by omega) <;> omega
  subst y0
  omega
end Ends
end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.Ends.bound
