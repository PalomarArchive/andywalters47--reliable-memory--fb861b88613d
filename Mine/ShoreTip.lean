module

public import Mine.ShoreSlim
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

/-! Strikes that reach the end pitches: colonies whose centre lies well inside our row are excluded as well when all hits
are within 11.9 pitches of the inner rim. `EndNear` is asked of the remaining colonies only. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {a b s t u v w T : Time} {i k n m N : ℕ} {x O : ℤ}
  {r : Rims j.s}


/-- The centre of O is 22 or more pitches inside our left end, and the hits are within 11.9 pitches of the inner rim. -/
def FlankLeft (e : j.RecoveryWindow) (r : Rims j.s) (O : ℤ) : Prop :=
  e.y ≤ O+(center j.s-22)*j.s.B ∧
    ∀ z w, hitAt j.s j.L j.h e.y e.a false z w → (10*(r.R:ℤ)-119)*j.s.B ≤ 10*(z-e.y)

/-- The mirror statement for the right end. -/
def FlankRight (e : j.RecoveryWindow) (r : Rims j.s) (O : ℤ) : Prop :=
  O+(center j.s+22)*j.s.B ≤ e.y+((j.s.Q:ℤ)-1)*j.s.B ∧
    ∀ z w, hitAt j.s j.L j.h e.y e.a false z w → 10*(z-e.y) ≤ (10*(r.L:ℤ)+119)*j.s.B

namespace Urgent
variable (q : e.Urgent i v a b)
include q

theorem flank_left_none (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R) (cover : e.nearClear r)
    (some' : 1 ≤ r.R) (small : r.R ≤ 17) (low : O < e.y) (flank : e.FlankLeft r O) (last : T ≤ v+60000000*j.s.high)
    (seen : e.planted r a T) (lo : e.y-3*(j.s.B:ℤ) ≤ x) (hi : x < e.y+(r.R:ℤ)*j.s.B)
    (ht : t ∈ Set.Icc (v+22*j.s.high+6596*j.s.high) T) : ¬belonging j.A O x t := by
  obtain ⟨deep,close⟩ := flank
  have size := q.core.size
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have center₀ : center j.s = (j.s.Q:ℤ)/2 := rfl
  obtain ⟨n,n₀,n₁⟩ : ∃ n : ℕ, e.y ≤ O+(n:ℤ)*j.s.B ∧ O+(n:ℤ)*j.s.B < e.y+j.s.B := by
    have rem₀ := Int.emod_nonneg (O-e.y) pos.ne'
    have rem₁ := Int.emod_lt_of_pos (O-e.y) pos
    have split₀ := Int.mul_ediv_add_emod (O-e.y) j.s.B
    have neg : (O-e.y)/j.s.B < 0 := Int.ediv_neg_of_neg_of_pos (by omega) pos
    refine ⟨(-((O-e.y)/j.s.B)).toNat,?_⟩
    rw [Int.toNat_of_nonneg (by omega),neg_mul,mul_comm]
    omega
  have edge : (n:ℤ)+22 ≤ center j.s := by
    have : (n:ℤ)*j.s.B < (center j.s-22+1)*j.s.B := by rw [add_mul]; omega
    have := lt_of_mul_lt_mul_right this pos.le
    omega
  obtain ⟨g,hg⟩ : ∃ g, g+r.R = 18 := ⟨18-r.R,by omega⟩
  have gr : (g:ℤ)*j.s.B+(r.R:ℤ)*j.s.B = 18*j.s.B := by rw [←add_mul]; congr 1; exact_mod_cast hg
  have one₀ : 1*(j.s.B:ℤ) ≤ (r.R:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have one₁ : 1*(j.s.B:ℤ) ≤ (g:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have wideQ : 100*(j.s.B:ℤ) ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have line : O+((n:ℤ)-((g+3:ℕ):ℤ)*sign true)*(j.s.B:ℤ) = O+(n:ℤ)*j.s.B-(g:ℤ)*j.s.B-3*j.s.B := by
    simp only [sign,ite_true]; push_cast; ring
  by_cases thin : n ≤ g+3
  · have : (n:ℤ)*j.s.B ≤ ((g:ℤ)+3)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
    rw [add_mul] at this
    exact q.slim_left_none f cover some' (by omega) low (by unfold SlimLeft; omega) last seen lo hi ht
  have far : ((g:ℤ)+4)*j.s.B ≤ (n:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  rw [add_mul] at far
  have done := q.flank_none (O:=O) (T:=T) (c:=true) (n:=n) (g:=g) (lo:=O+(n:ℤ)*j.s.B-(g:ℤ)*j.s.B-3*j.s.B)
    (hi:=e.y+(r.R:ℤ)*j.s.B) f init big low.ne' (by omega)
    (by simp only [ite_true]; rw [abs_lt]; unfold Nineteen.place; simp only [Nat.cast_zero,zero_mul,add_zero]; omega)
    (by simpa using edge) (by omega)
    (by
      intro z s hit
      have h := close z s hit
      have split : (z-(O+((n:ℤ)-((g-1:ℕ):ℤ)*sign true)*(j.s.B:ℤ)))*sign true =
          z-(O+(n:ℤ)*j.s.B)+(g:ℤ)*j.s.B-j.s.B := by
        rw [Nat.cast_sub (by omega : 1 ≤ g)]
        simp only [sign,ite_true]; push_cast; ring
      rw [split]
      rw [sub_mul,mul_assoc] at h
      omega)
    (by omega) (by rw [add_mul]; omega) (by omega) last
    (by
      intro y loc off u hu host
      have step : Gap15.near j.A y true = y+j.s.B := rfl
      generalize Gap15.near j.A y true = Y at *
      rw [Set.mem_Ico] at loc off
      refine q.near_none f cover last seen ⟨by omega,?_⟩ ?_ u hu ⟨host.1,fun g => low.ne (host.2.symm.trans g)⟩
      · change Y < e.y+(j.s.Q:ℤ)*j.s.B
        omega
      intro g₀
      have : Y < e.y+(r.R:ℤ)*j.s.B := g₀.2
      omega)
    (by
      intro y hy u h stuck
      have eq : y-index (atCell j.A ⟨y,u⟩).toHead*j.s.B = O := h.2
      have zero : index (atCell j.A ⟨y,u⟩).toHead = 0 := stuck
      rw [zero,zero_mul,sub_zero] at eq
      have := hy.1
      omega)
    (by rw [line]; exact ⟨le_rfl,by omega⟩)
    (by
      intro y hy off h eq
      have step : Gap15.near j.A y (!true) = y-j.s.B := rfl
      rw [eq] at off
      rw [step] at eq
      rw [Set.mem_Ico] at hy off
      have shape : ((n:ℤ)-g-3-1)*j.s.B = (n:ℤ)*j.s.B-(g:ℤ)*j.s.B-3*j.s.B-j.s.B := by ring
      have a₀ : ((n:ℤ)-g-3-1)*j.s.B ≤ h*j.s.B := by omega
      have a₁ : h*j.s.B < ((n:ℤ)-g-3-1+1)*j.s.B := by rw [add_mul]; omega
      have b₀ := le_of_mul_le_mul_right a₀ pos
      have b₁ := lt_of_mul_lt_mul_right a₁ pos.le
      simp only [sign,ite_true]; push_cast
      omega)
    (by omega)
  exact done.2 x ⟨by omega,hi⟩ t ht

/-- The mirror statement for the right end. -/
theorem flank_right_none (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R) (cover : e.nearClear r)
    (some' : r.L < j.s.Q) (small : j.s.Q ≤ r.L+17) (high : e.y < O) (flank : e.FlankRight r O) (last : T ≤ v+60000000*j.s.high)
    (seen : e.planted r a T) (over : O < e.y+(j.s.Q:ℤ)*j.s.B) (lo : e.y+(r.L:ℤ)*j.s.B ≤ x)
    (hi : x < e.y+((j.s.Q:ℤ)+3)*j.s.B) (ht : t ∈ Set.Icc (v+22*j.s.high+6596*j.s.high) T) : ¬belonging j.A O x t := by
  obtain ⟨deep,close⟩ := flank
  have size := q.core.size
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have center₀ : center j.s = (j.s.Q:ℤ)/2 := rfl
  obtain ⟨E,hE⟩ : ∃ E, E = e.y+(j.s.Q:ℤ)*j.s.B-j.s.B := ⟨_,rfl⟩
  have base : Nineteen.place j.s e.y (j.s.Q-1) = E := by
    simp only [Nineteen.place]
    rw [Nat.cast_sub (by omega : 1 ≤ j.s.Q),Nat.cast_one,sub_mul,one_mul,hE]
    ring
  obtain ⟨n,n₀,n₁⟩ : ∃ n : ℕ, E ≤ O+(n:ℤ)*j.s.B ∧ O+(n:ℤ)*j.s.B < E+j.s.B := by
    have rem₀ := Int.emod_nonneg (O-E) pos.ne'
    have rem₁ := Int.emod_lt_of_pos (O-E) pos
    have split₀ := Int.mul_ediv_add_emod (O-E) j.s.B
    have neg : (O-E)/j.s.B < 1 := (Int.ediv_lt_iff_lt_mul pos).mpr (by omega)
    refine ⟨(-((O-E)/j.s.B)).toNat,?_⟩
    rw [Int.toNat_of_nonneg (by omega),neg_mul,mul_comm]
    omega
  have on : (n:ℤ) < j.s.Q := lt_of_mul_lt_mul_right (a:=(j.s.B:ℤ)) (by omega) pos.le
  have edge : center j.s+22 ≤ (n:ℤ) := by
    rw [sub_mul,one_mul] at deep
    exact le_of_mul_le_mul_right (a:=(j.s.B:ℤ)) (by omega) pos
  obtain ⟨g,hg⟩ : ∃ g, g+j.s.Q = 18+r.L := ⟨18+r.L-j.s.Q,by omega⟩
  have gr : (g:ℤ)*j.s.B+(j.s.Q:ℤ)*j.s.B = 18*j.s.B+(r.L:ℤ)*j.s.B := by
    rw [←add_mul,←add_mul]; congr 1; exact_mod_cast hg
  have one₁ : 1*(j.s.B:ℤ) ≤ (g:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have one₂ : (g:ℤ)*j.s.B ≤ 17*(j.s.B:ℤ) := mul_le_mul_of_nonneg_right (by omega) pos.le
  have wideL : 50*(j.s.B:ℤ) ≤ (r.L:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have someL : ((r.L:ℤ)+1)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  rw [add_mul] at someL hi
  have line : O+((n:ℤ)-((g+3:ℕ):ℤ)*sign false)*(j.s.B:ℤ) = O+(n:ℤ)*j.s.B+(g:ℤ)*j.s.B+3*j.s.B := by
    simp only [sign,Bool.false_eq_true,ite_false]; push_cast; ring
  by_cases thin : j.s.Q ≤ n+g+4
  · have : (j.s.Q:ℤ)*j.s.B ≤ ((n:ℤ)+g+4)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
    rw [add_mul,add_mul] at this
    exact q.slim_right_none f cover some' (by omega) high
      (by unfold SlimRight; rw [sub_mul,one_mul,add_mul]; omega) last seen lo (by rw [add_mul]; omega) ht
  have end₀ : ((n:ℤ)+g+5)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  rw [add_mul,add_mul] at end₀
  have done := q.flank_none (O:=O) (T:=T) (c:=false) (n:=n) (g:=g) (lo:=e.y+(r.L:ℤ)*j.s.B)
    (hi:=O+(n:ℤ)*j.s.B+(g:ℤ)*j.s.B+3*j.s.B+1) f init big high.ne (by omega)
    (by simp only [Bool.false_eq_true,ite_false]; rw [base,abs_lt]; unfold Nineteen.place; omega)
    (by simpa using edge) (by omega)
    (by
      intro z s hit
      have h := close z s hit
      have split : (z-(O+((n:ℤ)-((g-1:ℕ):ℤ)*sign false)*(j.s.B:ℤ)))*sign false =
          O+(n:ℤ)*j.s.B-z+(g:ℤ)*j.s.B-j.s.B := by
        rw [Nat.cast_sub (by omega : 1 ≤ g)]
        simp only [sign,Bool.false_eq_true,ite_false]; push_cast; ring
      rw [split]
      rw [add_mul,mul_assoc] at h
      omega)
    (by omega) (by rw [add_mul]; omega) (by omega) last
    (by
      intro y loc off u hu host
      have step : Gap15.near j.A y false = y-j.s.B := rfl
      generalize Gap15.near j.A y false = Y at *
      rw [Set.mem_Ico] at loc off
      refine q.near_none f cover last seen ⟨by omega,?_⟩ ?_ u hu ⟨host.1,fun g => high.ne' (host.2.symm.trans g)⟩
      · change Y < e.y+(j.s.Q:ℤ)*j.s.B
        omega
      intro g₀
      have : e.y+(r.L:ℤ)*j.s.B ≤ Y := g₀.1
      omega)
    (by
      intro y hy u h stuck
      have eq : y-index (atCell j.A ⟨y,u⟩).toHead*j.s.B = O := h.2
      have top : index (atCell j.A ⟨y,u⟩).toHead = (j.s.Q:ℤ)-1 := stuck
      rw [top,sub_mul,one_mul] at eq
      have := hy.2
      omega)
    (by rw [line]; exact ⟨by omega,by omega⟩)
    (by
      intro y hy off h eq
      have step : Gap15.near j.A y (!false) = y+j.s.B := rfl
      rw [eq] at off
      rw [step] at eq
      rw [Set.mem_Ico] at hy off
      have shape : ((n:ℤ)+g+3)*j.s.B = (n:ℤ)*j.s.B+(g:ℤ)*j.s.B+3*j.s.B := by ring
      have a₀ : ((n:ℤ)+g+3)*j.s.B < h*j.s.B := by omega
      have a₁ : h*j.s.B < ((n:ℤ)+g+3+1+1)*j.s.B := by rw [add_mul,add_mul]; omega
      have b₀ := lt_of_mul_lt_mul_right a₀ pos.le
      have b₁ := lt_of_mul_lt_mul_right a₁ pos.le
      simp only [sign,Bool.false_eq_true,ite_false]; push_cast
      omega)
    (by omega)
  exact done.2 x ⟨lo,by omega⟩ t ht
end Urgent
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.flank_left_none
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.flank_right_none
