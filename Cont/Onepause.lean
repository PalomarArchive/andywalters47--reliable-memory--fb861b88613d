module

public import Cont.Lateshort
public import Cont.Law
public import Cont.Alone

/-! **The late cells of a rival left arm stand in the way only once.** Beside a standing row o, two late cells of left arms over the
next body to the right, one at the date s and one at n, are less than `lateN` + 533·Q dates apart: both belong to the same arm of the
same row, and an arm as old as that stands for less than `lateN` dates. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {o y y₁ y₂ z z' k l : ℤ} {a N n m s : ℕ} {t lo : Time}

/-- A late left arm cell belongs to a row: its pitch is the residue of its address, and the address is that pitch less Q. -/
theorem shielded_row (sh : shielded (j.data y t)) :
    ∃ k : ℤ, 0 ≤ k ∧ k < j.s.Q ∧ aimed j (y-k*(j.s.B:ℤ)) k t ∧ rawAt j y t = k-j.s.Q ∧ Ext.wing j y false t := by
  have w : Ext.wing j y false t := .inr sh.1
  have far := Ext.wing_far w
  have q2 := two_le j
  have ar := Ext.wing_arm w
  unfold away at far
  simp only [Bool.false_eq_true,ite_false] at far
  have r : rawAt j y t = ((j.data y t).repair.addr.val:ℤ) := rfl
  have e : pt j (y-(rawAt j y t+j.s.Q)*(j.s.B:ℤ)) (rawAt j y t+j.s.Q) = y := by unfold pt; ring
  refine ⟨rawAt j y t+j.s.Q,by omega,by omega,?_,by ring,w⟩
  unfold aimed
  rw [e]
  refine ⟨ar,?_⟩
  have : rawAt j y t = (rawAt j y t+j.s.Q)+(j.s.Q:ℤ)*(-1) := by ring
  conv_lhs => rw [this,Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt (by omega) (by omega)

/-- The row of a late left arm cell is full before. -/
theorem Rowsites.shield_full (R : Rowsites j z a N) (short : N ≤ 1300000000000*(j.s.Q*highN j.s)) (nN : n ≤ N)
    (on : aimed j z k (date a n)) (sh : shielded (j.data (pt j z k) (date a n))) (k0 : 0 ≤ k) (kQ : k < j.s.Q)
    (l0 : 0 ≤ l) (lQ : l < j.s.Q) (mn : m+533*(j.s.Q*highN j.s) ≤ n) : aimed j z l (date a m) := by
  have two := two_le j
  have g := sh.2
  have last : j.s.U ≤ ageOf j (pt j z k) (date a n)+1+12000*j.s.Q := by
    change j.s.U-1 ≤ ageOf j (pt j z k) (date a n)+12000*j.s.Q at g
    omega
  obtain ⟨ar,rw',_⟩ := R.line_by short nN on last (by omega) k0 kQ l0 lQ mn
  refine ⟨ar,?_⟩
  rw [rw',← add_sub_assoc,add_sub_right_comm]
  have h := on.2
  have e := Int.emod_add_mul_ediv (rawAt j (pt j z k) (date a n)) (j.s.Q:ℤ)
  rw [h] at e
  rw [← e]
  have : k+(j.s.Q:ℤ)*(rawAt j (pt j z k) (date a n)/(j.s.Q:ℤ))-k+l = l+(j.s.Q:ℤ)*(rawAt j (pt j z k) (date a n)/(j.s.Q:ℤ)) := by ring
  rw [this,Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt l0 lQ

/-- A base which overlaps a standing row has no full arm. -/
theorem upright.not_full (st : upright j o t) (ne : z ≠ o) (near : |z-o| < (j.s.Q:ℤ)*j.s.B)
    (f : ∀ l : ℤ, 0 ≤ l → l < j.s.Q → aimed j z l t) : False := by
  obtain ⟨l,l',l0,lQ,l0',lQ',c,_⟩ := overlap_pair ne near
  have x := st l l0 lQ
  have x' := f l' l0' lQ'
  have k' : (j.A.F (j.A.h (pt j o l) t)).kind = .member := x.1
  have e := live_apart (by rw [k']; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩) x'.1.1 c
  exact x'.1.2 (by rw [← e]; exact k')

/-- **One pause.** -/
theorem one_pause (C : ∀ z, o < z → z < o+3*((j.s.Q:ℤ)*j.s.B) → Clean j z a N)
    (A : ∀ b, o+2*((j.s.Q:ℤ)*j.s.B) ≤ b → b < o+3*((j.s.Q:ℤ)*j.s.B) → armSites j b a N)
    (dry : ∀ b, o+2*((j.s.Q:ℤ)*j.s.B) ≤ b → b < o+3*((j.s.Q:ℤ)*j.s.B) → j.rimClear b lo (date a N)) (early : lo+j.s.high < date a 0)
    (K : 4096 ≤ j.s.plan.K) (wide : 160000000000000000 ≤ j.s.Q)
    (st : upright j o (date a (s-533*(j.s.Q*highN j.s)))) (late : 533*(j.s.Q*highN j.s) ≤ s)
    (gap : s+lateN j+533*(j.s.Q*highN j.s) ≤ n) (near : n ≤ s+1290000000000*(j.s.Q*highN j.s)) (nN : n ≤ N)
    (x₁ : o+(j.s.Q:ℤ)*j.s.B ≤ y₁) (x₁' : y₁ < o+2*((j.s.Q:ℤ)*j.s.B)) (sh₁ : shielded (j.data y₁ (date a s)))
    (x₂ : o+(j.s.Q:ℤ)*j.s.B ≤ y₂) (x₂' : y₂ < o+2*((j.s.Q:ℤ)*j.s.B)) (sh₂ : shielded (j.data y₂ (date a n))) : False := by
  have b : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have q2 := two_le j
  have H := highN_pos j
  obtain ⟨X,hX⟩ : ∃ X, X = j.s.Q*highN j.s := ⟨_,rfl⟩
  have ls : lateN j = 102010000000*X := by rw [hX]; rfl
  rw [← hX] at st late gap near
  have X1 : 1 ≤ X := by rw [hX]; exact Nat.mul_pos (by omega) H
  obtain ⟨r,hr⟩ : ∃ r, r = s-533*X := ⟨_,rfl⟩
  obtain ⟨M,hM⟩ : ∃ M, M = n-r := ⟨_,rfl⟩
  have sh (i : ℕ) : date (a+r) i = date a (r+i) := SteadyBirth.date_shift ..
  have es : date (a+r) (533*X) = date a s := by rw [sh]; congr 1; omega
  have en : date (a+r) M = date a n := by rw [sh]; congr 1; omega
  have short : M ≤ 1300000000000*(j.s.Q*highN j.s) := by rw [← hX]; omega
  have body (k : ℤ) (k0 : 0 ≤ k) (kQ : k < j.s.Q) : 0 ≤ k*(j.s.B:ℤ) ∧ k*(j.s.B:ℤ) ≤ (j.s.Q:ℤ)*j.s.B-j.s.B := by
    refine ⟨mul_nonneg k0 b.le,?_⟩
    have := mul_le_mul_of_nonneg_right (by omega : k ≤ (j.s.Q:ℤ)-1) b.le
    rwa [sub_mul,one_mul] at this
  have row (z : ℤ) (z0 : o < z) (z1 : z < o+3*((j.s.Q:ℤ)*j.s.B)) : Rowsites j z (a+r) M := ((C z z0 z1).part (by omega)).rowsites
  rw [← es] at sh₁
  rw [← en] at sh₂
  obtain ⟨k₁,k₁0,k₁Q,aim₁,raw₁,_⟩ := shielded_row sh₁
  obtain ⟨k₂,k₂0,k₂Q,aim₂,raw₂,w₂⟩ := shielded_row sh₂
  have b₁ := body k₁ k₁0 k₁Q
  have b₂ := body k₂ k₂0 k₂Q
  obtain ⟨z,hz⟩ : ∃ z, z = y₁-k₁*(j.s.B:ℤ) := ⟨_,rfl⟩
  obtain ⟨z',hz'⟩ : ∃ z', z' = y₂-k₂*(j.s.B:ℤ) := ⟨_,rfl⟩
  have e₁ : pt j z k₁ = y₁ := by rw [hz]; unfold pt; ring
  have e₂ : pt j z' k₂ = y₂ := by rw [hz']; unfold pt; ring
  rw [← hz] at aim₁
  rw [← hz'] at aim₂
  rw [← e₁] at sh₁ raw₁
  rw [← e₂] at sh₂ raw₂ w₂
  have R₁ := row z (by omega) (by omega)
  have R₂ := row z' (by omega) (by omega)
  have st' : upright j o (date (a+r) 0) := by rw [sh,Nat.add_zero,hr]; exact st
  have full₁ : ∀ l : ℤ, 0 ≤ l → l < j.s.Q → aimed j z l (date (a+r) 0) := fun l l0 lQ =>
    R₁.shield_full short (by omega) aim₁ sh₁ k₁0 k₁Q l0 lQ (by rw [← hX]; omega)
  have full₂ : ∀ l : ℤ, 0 ≤ l → l < j.s.Q → ∀ m, m+533*X ≤ M → aimed j z' l (date (a+r) m) := fun l l0 lQ m mM =>
    R₂.shield_full short le_rfl aim₂ sh₂ k₂0 k₂Q l0 lQ (by rw [← hX]; omega)
  -- neither row lies over the standing one
  have right₁ : o+(j.s.Q:ℤ)*j.s.B ≤ z := by
    by_contra! c
    exact st'.not_full (by omega) (by rw [abs_lt]; constructor <;> omega) full₁
  have right₂ : o+(j.s.Q:ℤ)*j.s.B ≤ z' := by
    by_contra! c
    exact st'.not_full (by omega) (by rw [abs_lt]; constructor <;> omega) fun l l0 lQ => full₂ l l0 lQ 0 (by omega)
  -- so they are one row
  have same : z' = z := by
    by_contra ne
    exact full_full ne (by rw [abs_lt]; constructor <;> omega) full₁ fun l l0 lQ => full₂ l l0 lQ 0 (by omega)
  subst same
  have F := (C z' (by omega) (by omega)).fund
  have gp := grow_place F
  have big := big_age F
  have g₁ : j.s.U ≤ ageOf j (pt j z' k₁) (date (a+r) (533*X))+1+12000*j.s.Q := by
    have g := sh₁.2
    change j.s.U-1 ≤ ageOf j (pt j z' k₁) (date (a+r) (533*X))+12000*j.s.Q at g
    omega
  have g₂ : j.s.U ≤ ageOf j (pt j z' k₂) (date (a+r) M)+1+12000*j.s.Q := by
    have g := sh₂.2
    change j.s.U-1 ≤ ageOf j (pt j z' k₂) (date (a+r) M)+12000*j.s.Q at g
    omega
  -- each cell of the row is old from s on
  have old : ∀ l : ℤ, 0 ≤ l → l < j.s.Q → ∀ q, q ≤ lateN j → j.s.U ≤ ageOf j (pt j z' l) (date (a+r) (533*X+q))+13000*j.s.Q := by
    intro l l0 lQ q qN
    obtain ⟨_,_,_,i,_,is,_,_,g⟩ := R₁.line_by (m := 0) short (by omega) aim₁ g₁ (by omega) k₁0 k₁Q l0 lQ (by rw [← hX]; omega)
    obtain ⟨_,_,_,i',mi,iM,_,all,_⟩ := R₂.line_by (m := 533*X+q) short le_rfl aim₂ g₂ (by omega) k₂0 k₂Q l0 lQ (by rw [← hX]; omega)
    have := ((R₂ l l0 lQ).keeps (m := i) (n := 533*X+q) (by omega) (by omega) fun v _ h => all v (by omega)).2
    omega
  obtain ⟨c,hc⟩ : ∃ c, c = z'+(j.s.Q:ℤ)*j.s.B := ⟨_,rfl⟩
  have spot_eq (m : ℕ) : Ext.spot j (endOf j c false) false (m:ℤ) = pt j z' ((j.s.Q:ℤ)-m) := by
    rw [hc]
    unfold Ext.spot endOf pt sign
    simp only [Bool.false_eq_true,ite_false]
    ring
  have sh' (i : ℕ) : date (a+s) i = date (a+r) (533*X+i) := by
    rw [SteadyBirth.date_shift,sh]; congr 1; omega
  have CP : Clean j c (a+s) (lateN j) := (C c (by omega) (by omega)).part (by omega)
  have AP : armSites j c (a+s) (lateN j) := fun D k kQ =>
    site_trunc (((A c (by omega) (by omega)).shift (r := s) (by omega)) D k kQ) (by omega)
  refine CP.late_short (D := false) AP (lo := lo) (fun x v u h q => dry c (by omega) (by omega) x v u h (q.trans ?_)) (early.trans_le ?_) K wide le_rfl
    (fun m i iN on => ?_) (fun i iN => ⟨((j.s.Q:ℤ)-k₂).toNat,?_⟩)
  · rw [SteadyBirth.date_shift]; exact date_le.mpr (by omega)
  · rw [SteadyBirth.date_shift]; exact date_le.mpr (by omega)
  · have far := Ext.wing_far on.1.1
    have e := on.1.2
    have := old ((j.s.Q:ℤ)-m) (by omega) (by omega) i iN
    rw [← spot_eq,← sh'] at this
    exact this
  · have S := R₂ k₂ k₂0 k₂Q
    have all := S.veteran (n := M) short le_rfl aim₂.1 g₂ (by omega)
    have kk := S.kind_keep (m := 533*X+i) (n := M) (by omega) le_rfl fun q _ h => all q h
    have ad := (S.keeps (m := 533*X+i) (n := M) (by omega) le_rfl fun q _ h => all q h).1
    have mc : ((((j.s.Q:ℤ)-k₂).toNat:ℕ):ℤ) = (j.s.Q:ℤ)-k₂ := Int.toNat_of_nonneg (by omega)
    have eS : Ext.spot j (endOf j c false) false (((j.s.Q:ℤ)-k₂).toNat:ℤ) = pt j z' k₂ := by
      rw [spot_eq,mc]; congr 1; ring
    have o' := old k₂ k₂0 k₂Q i iN
    unfold Ext.aboveAt Ext.onAt Ext.ageAt
    rw [eS,sh',mc]
    refine ⟨⟨.inr ?_,?_⟩,?_⟩
    · have : (atCell j.A ⟨pt j z' k₂,date (a+r) M⟩).kind = .growth false := sh₂.1
      exact kk.trans this
    · change away j.s false (rawAt j (pt j z' k₂) (date (a+r) (533*X+i))) = _
      rw [ad,raw₂]
      unfold away
      simp only [Bool.false_eq_true,ite_false]
      ring
    · change growAt j.s-j.s.Q < ageOf j (pt j z' k₂) (date (a+r) (533*X+i))
      omega

end
end Gacs.Paper.SteadyBirth
