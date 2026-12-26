module

public import Race.Follow
public import Race.Ascent

/-! The first fact of the climb, from the laws on who cuts whom. -/

@[expose] public section

namespace Gacs.Paper.Race.Link
open Follow Ascent
variable {ι : Type} (h : Homes ι) (q : ℕ)

/-- An uncut home in its stage, and a home whose stage began not long ago. -/
def world : World where
  home k z t := ∃ i, h.real i ∧ h.dig i = k ∧ h.site i = z ∧ h.start i ≤ t ∧ t ≤ h.stop i ∧ ¬h.lost i t
  big k z t := ∃ i, h.real i ∧ h.dig i = k ∧ h.site i = z ∧ h.start i ≤ t ∧ t ≤ h.start i+5*q*2^k

variable {h q} {inside : ℝ → Prop} {T₀ T₁ : ℝ} (law : Laws h q inside T₀ T₁)
include law

/-- A run can be followed for some of its own lengths. If a home with more than K digits comes near, this is seen at the end. -/
theorem from_run {K : ℕ} (i : ι) (ri : h.real i) (kK : h.dig i ≤ K) {t t' : ℝ} (si : h.start i ≤ t) (ei : t ≤ h.stop i)
    (late : T₀+7*q*2^K ≤ t) (room : ∀ y, |y-h.site i| ≤ spread q*2^K → inside y)
    (tt : t ≤ t') (near : t' ≤ t+4*q*2^h.dig i) (cap : t' ≤ T₁) :
    (∃ k' y, h.dig i ≤ k' ∧ k' ≤ K ∧ (world h q).home k' y t' ∧ |y-h.site i| ≤ spread q*2^k') ∨
      ∃ j, h.real j ∧ K < h.dig j ∧ h.start j ≤ t' ∧ t' ≤ h.start j+5*q*2^h.dig j ∧ |h.site j-h.site i| ≤ spread q*2^K+h.reach j := by
  have sh := law.short i ri
  have p : (0:ℝ) < 2^h.dig i := by positivity
  have le : (2:ℝ)^h.dig i ≤ 2^K := pow_le_pow_right₀ (by norm_num) kK
  have q0 : (0:ℝ) ≤ q := Nat.cast_nonneg _
  have qk : (0:ℝ) ≤ q*2^h.dig i := by positivity
  have qK : (q:ℝ)*2^h.dig i ≤ q*2^K := mul_le_mul_of_nonneg_left le q0
  have a : At h q K (h.dig i) T₀ (h.site i) (slack q) i :=
    ⟨ri,rfl,by rw [sub_self,abs_zero]; positivity,by linarith⟩
  rcases follow law room cap _ _ rfl kK i a (si.trans tt) (by linarith) with
    ⟨j,rj,lo,hi,sj,ej,whole,d⟩|⟨j,rj,hi,sj,ej,d⟩
  · exact Or.inl ⟨h.dig j,h.site j,lo,hi,⟨j,rj,rfl,rfl,sj,ej,whole⟩,d⟩
  · exact Or.inr ⟨j,rj,hi,sj,ej,d⟩

/-- `keep`, for homes which start late enough and stand far enough inside, for m such steps. -/
theorem keep {f : ℕ → ℝ} (arm : ∀ j, h.real j → h.reach j ≤ f (h.dig j)) {K : ℕ} (m : ℕ) {k : ℕ} (kK : k ≤ K) {z t t' : ℝ}
    (now : (world h q).home k z t)
    (late : T₀+7*q*2^K ≤ t) (room : ∀ y, |y-z| ≤ (m+1:ℕ)*spread q*2^K → inside y)
    (tt : t ≤ t') (near : t' ≤ t+(m+1:ℕ)*(4*q*2^k)) (cap : t' ≤ T₁) :
    (∃ k' y, k ≤ k' ∧ k' ≤ K ∧ (world h q).home k' y t' ∧ |y-z| ≤ (m+1:ℕ)*spread q*2^k') ∨
      (world h q).tall K ((m+1:ℕ)*spread q) f z t t' := by
  have q0 : (0:ℝ) ≤ q := Nat.cast_nonneg _
  have s0 : (0:ℝ) ≤ spread q := Nat.cast_nonneg _
  induction m generalizing k z t with
  | zero =>
    obtain ⟨i,ri,rfl,rfl,si,ei,_⟩ := now
    rcases from_run law i ri kK si ei late (by simpa using room) tt (by simpa using near) cap with h|⟨j,rj,hi,sj,ej,d⟩
    · exact .inl (by simpa using h)
    · exact Or.inr ⟨h.dig j,h.site j,t',⟨j,rj,rfl,rfl,sj,ej⟩,hi,tt,le_rfl,d.trans (by have := arm j rj; push_cast; linarith)⟩
  | succ m ih =>
    have pK : (0:ℝ) < 2^K := by positivity
    have sK : (0:ℝ) ≤ spread q*2^K := by positivity
    have mK : (0:ℝ) ≤ m*(spread q*2^K) := by positivity
    have pk : (0:ℝ) ≤ q*2^k := by positivity
    have mk : (0:ℝ) ≤ m*(q*2^k) := by positivity
    have cut : min t' (t+4*q*2^k) ≤ t' := min_le_left _ _
    have lo : t ≤ min t' (t+4*q*2^k) := le_min tt (by linarith)
    obtain ⟨i,ri,rfl,rfl,si,ei,_⟩ := now
    rcases from_run law i ri kK si ei late (fun y hy => room y (hy.trans (by push_cast; linarith))) lo (min_le_right _ _) (cut.trans cap) with
      ⟨k',y,kk,k'K,now,d⟩|⟨j,rj,hi,sj,ej,d⟩
    · have le : (2:ℝ)^h.dig i ≤ 2^k' := pow_le_pow_right₀ (by norm_num) kk
      have le' : (2:ℝ)^k' ≤ 2^K := pow_le_pow_right₀ (by norm_num) k'K
      have d' : |y-h.site i| ≤ spread q*2^K := d.trans (mul_le_mul_of_nonneg_left le' s0)
      have rm : ∀ x, |x-y| ≤ (m+1:ℕ)*spread q*2^K → inside x := fun x hx => room x (by
        have tri := abs_sub_le x y (h.site i)
        push_cast at hx ⊢; linarith)
      have nr : t' ≤ min t' (t+4*q*2^h.dig i)+(m+1:ℕ)*(4*q*2^k') := by
        rcases min_choice t' (t+4*q*2^h.dig i) with h'|h'
        · rw [h']
          have : (0:ℝ) ≤ (m+1:ℕ)*(4*q*2^k') := by positivity
          linarith
        · rw [h']
          have := mul_le_mul_of_nonneg_left le (by positivity : (0:ℝ) ≤ (m+1:ℕ)*(4*q))
          push_cast at near this ⊢; linarith
      rcases ih k'K now (late.trans lo) rm cut nr with ⟨k₂,y₂,a,b,n₂,d₂⟩|⟨k₂,y₂,s,b,a,s1,s2,d₂⟩
      · refine .inl ⟨k₂,y₂,kk.trans a,b,n₂,?_⟩
        have : (2:ℝ)^k' ≤ 2^k₂ := pow_le_pow_right₀ (by norm_num) a
        have := mul_le_mul_of_nonneg_left this s0
        have tri := abs_sub_le y₂ y (h.site i)
        push_cast at d₂ ⊢; linarith
      · refine .inr ⟨k₂,y₂,s,b,a,lo.trans s1,s2,?_⟩
        have tri := abs_sub_le y₂ y (h.site i)
        push_cast at d₂ ⊢; linarith
    · refine Or.inr ⟨h.dig j,h.site j,_,⟨j,rj,rfl,rfl,sj,ej⟩,hi,lo,cut,d.trans ?_⟩
      have := arm j rj
      push_cast; linarith

end Gacs.Paper.Race.Link
#print axioms Gacs.Paper.Race.Link.keep
