module

public import Cont32.Flags

/-! The price of a flag, summed over the causes. -/

@[expose] public section

namespace Cont32
open MeasureTheory Gacs.Paper
open Gacs.Strong (Word Triple Table line localRow)
open Seven (Paths MarkedRule timeMark covers region Region exactly strip)
open scoped Classical ENNReal
noncomputable section

theorem covers_or {q : ℕ} {P : Seven.Wide.Noise q} {V : Region} {D E : Set (Paths q)} {b c : ℝ≥0∞}
    (h : covers P V D b) (k : covers P V E c) : covers P V (D ∪ E) (b+c) := by
  obtain ⟨F,A,N,p⟩ := h
  obtain ⟨G,B,N',p'⟩ := k
  refine ⟨_,by simpa only [Set.union_self] using Seven.combine A B,max N N',fun n hn w hw => ?_⟩
  rcases hw with hw | hw
  · exact (p n ((le_max_left _ _).trans hn) w hw).trans le_self_add
  · exact (p' n ((le_max_right _ _).trans hn) w hw).trans le_add_self

/-- A finite family of events at one price each. -/
theorem family {q : ℕ} {P : Seven.Wide.Noise q} {V : Region} (I : Finset ℕ) {ev : ℕ → Set (Paths q)}
    {re : ℕ → Region} {c : ℝ} (_ : 0 ≤ c) {n : ℕ} (card : I.card ≤ n) (each : ∀ i ∈ I, covers P (re i) (ev i) (ENNReal.ofReal c))
    (sub : ∀ i ∈ I, re i ⊆ V) : covers P V {w | ∃ i ∈ I, w ∈ ev i} (ENNReal.ofReal (n*c)) := by
  refine Seven.monotone (Seven.sum each) ?_ Set.Subset.rfl ?_
  · rintro z ⟨i,hi,hz⟩; exact sub i hi hz
  · rw [Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
    exact mul_le_mul_left (by exact_mod_cast card) _

namespace Machine
variable {m : ℕ} {q : ℕ} {Tr : MarkedRule q} {big : 1 ≤ m} {M g : ℕ} {δ e : ℝ} {R : Rates (bits m q)}

def cost1 (m M : ℕ) : ℝ := Real.exp (-(((2^m:ℕ):ℝ)*(1/(M:ℝ))^2/2))
def cost2 (m M : ℕ) : ℝ := Real.exp (-(((2^m:ℕ):ℝ)*(1/(M:ℝ))^2/6))
def cost3 (m M : ℕ) : ℝ := Real.exp (-(((2^m/(8*M):ℕ):ℝ)*1^2/6))

def total (m M g : ℕ) (f : ℝ) : ℝ :=
  (2*M+14:ℕ)*cost1 m M + ((2*M+14:ℕ)*cost2 m M + ((2*M+14:ℕ)*cost3 m M + (2*((M+4)*g)+3:ℕ)*f))

variable (h : smallStep R δ) (s : Slice M g δ) (nr : Near Tr big R M e)

/-- A flag costs at most the sum over its causes in the last two periods. -/
theorem flags_paid (nr : Near Tr big R M e) (mark : timeMark Tr) :
    Ten.restores (exactly (discretize R h)) ⟨1,(clock m M g s.big s.parts).up,Nat.one_pos,
      by exact_mod_cast (Cell.up_pos (clock m M g s.big s.parts))⟩
      (fun w => Ten.damage (Ten.base q).bad (Cell.mark (clock m M g s.big s.parts) Tr w))
      (ENNReal.ofReal (total m M g (δ*spread m q e))) := by
  intro c
  have gp := s.parts
  have Mb := s.big
  set up := (M+4)*g with hup
  have upg : 20*g ≤ up := Nat.mul_le_mul_right _ (by omega)
  let τ : ℝ := -c.2
  let T := ⌊τ⌋₊
  let B := T-(2*up+3)
  -- what a hit says
  have hits (w) (hw : w ∈ Ten.hits ⟨1,(clock m M g s.big s.parts).up,Nat.one_pos,
      by exact_mod_cast (Cell.up_pos (clock m M g s.big s.parts))⟩
      (fun w => Ten.damage (Ten.base q).bad (Cell.mark (clock m M g s.big s.parts) Tr w)) c) :
      ∃ n, up ≤ n ∧ n ≤ T ∧ T ≤ n+up ∧ (clock m M g s.big s.parts).flag Tr w n c.1 := by
    obtain ⟨p,⟨a,b⟩,y,d,rfl,f⟩ := hw
    simp only [Gacs.Restore.slab,Ten.point,Nat.cast_one] at a
    obtain rfl : y = c.1 := by omega
    have f : (clock m M g s.big s.parts).flag Tr w ⌊d⌋₊ c.1 := of_decide_eq_true f
    have lo : c.2 ≤ -(d:ℝ) := b.1
    have hi : -(d:ℝ) < c.2+(up:ℝ) := b.2
    have dT : (d:ℝ) ≤ τ := by simp only [τ]; linarith
    refine ⟨⌊d⌋₊,f.2.1,?_,?_,f⟩
    · refine Nat.le_floor ?_
      exact (show ((⌊d⌋₊:ℕ):ℝ) ≤ d by exact_mod_cast Nat.floor_le (zero_le : 0 ≤ d)).trans dT
    · have : (d:ℝ) < ⌊d⌋₊+1 := by exact_mod_cast Nat.lt_floor_add_one d
      have t0 : 0 ≤ τ := d.coe_nonneg.trans dT
      have := (Nat.floor_lt t0).mpr (show τ < ((⌊d⌋₊+up+1:ℕ):ℝ) by push_cast; simp only [τ]; linarith)
      change T < _ at this
      omega
  by_cases big' : up ≤ T
  swap
  · refine Seven.monotone (Seven.impossible _ ∅ 0) (Set.empty_subset _) (fun w hw => ?_) zero_le
    obtain ⟨n,a,b,_⟩ := hits w hw
    omega
  have t0 : 0 ≤ τ := by
    by_contra n
    have : T = 0 := Nat.floor_of_nonpos (not_le.mp n).le
    omega
  have Tτ : (T:ℝ) ≤ τ := Nat.floor_le t0
  have τT : τ < T+1 := Nat.lt_floor_add_one τ
  have place (d : ℕ) (d0 : 0 < d) (a : T < d+7*up) (b : d ≤ T+6*up) :
      (c.1,(d:Time)) ∈ region (Ten.window ⟨1,(clock m M g s.big s.parts).up,Nat.one_pos,
        by exact_mod_cast (Cell.up_pos (clock m M g s.big s.parts))⟩ c) := by
    rw [Ten.region_iff]
    refine ⟨by exact_mod_cast d0,?_,?_,?_⟩
    · simp only [Ten.spanMargin,Ten.point,Nat.cast_one]; omega
    · change c.2-6*((up:ℕ):ℝ) ≤ -((d:Time):ℝ)
      have : (d:ℝ) ≤ T+6*up := by exact_mod_cast b
      push_cast [hup] at *
      simp only [τ] at Tτ
      linarith
    · change -((d:Time):ℝ) < c.2+7*((up:ℕ):ℝ)
      have : (T:ℝ)+1 ≤ d+7*up := by exact_mod_cast a
      push_cast [hup] at *
      simp only [τ] at τT
      linarith
  let I := Finset.Ico (B/g) (T/g+2)
  have mI {i} (hi : i ∈ I) : B < i*g+g ∧ i*g ≤ T+g := by
    obtain ⟨a,b⟩ := Finset.mem_Ico.mp hi
    have := Nat.div_add_mod B g; have := Nat.mod_lt B gp
    have := Nat.div_mul_le_self T g
    have := Nat.mul_le_mul_right g a
    have := Nat.mul_le_mul_right g (show i ≤ T/g+1 by omega)
    rw [mul_comm g] at *
    rw [add_mul] at this
    constructor <;> omega
  have strips (l : ℕ) (hl : l ≤ up) : ∀ i ∈ I, strip c.1 (i*g) l ⊆ region (Ten.window ⟨1,(clock m M g s.big s.parts).up,Nat.one_pos,
        by exact_mod_cast (Cell.up_pos (clock m M g s.big s.parts))⟩ c) := by
    rintro i hi ⟨y,t⟩ ⟨rfl,j,jl,rfl⟩
    obtain ⟨a,b⟩ := mI hi
    have := place (i*g+j+1) (by omega) (by omega) (by omega)
    convert this using 2
    push_cast; ring
  have cI : I.card ≤ 2*M+14 := by
    rw [Nat.card_Ico]
    have : T/g ≤ B/g+(2*M+11) := by
      rw [← Nat.add_mul_div_right _ _ gp]
      refine Nat.div_le_div_right ?_
      have : (2*M+11)*g = 2*up+3*g := by rw [hup]; ring
      omega
    omega
  have wide3 : (M-3)*g ≤ up := Nat.mul_le_mul_right _ (by omega)
  have wide3' : (M+3)*g ≤ up := Nat.mul_le_mul_right _ (by omega)
  have p1 := family I (Real.exp_nonneg _) cI (fun i _ => fast_paid h s nr c.1 (i*g)) (strips _ wide3)
  have p2 := family I (Real.exp_nonneg _) cI (fun i _ => slow_paid h s nr c.1 (i*g)) (strips _ wide3')
  have p3 := family I (Real.exp_nonneg _) cI (fun i _ => idle_paid h s nr c.1 (i*g)) (strips _ (by omega))
  have p4 := family (V := region (Ten.window ⟨1,(clock m M g s.big s.parts).up,Nat.one_pos,
        by exact_mod_cast (Cell.up_pos (clock m M g s.big s.parts))⟩ c)) (Finset.Ico B T)
    (mul_nonneg h.1.le (spread_nonneg nr)) (n := 2*up+3) (by rw [Nat.card_Ico]; omega)
    (fun j _ => illegal_paid h nr c.1 j) (fun j hj z hz => by
      obtain ⟨a,b⟩ := Finset.mem_Ico.mp hj
      rw [show z = _ from hz]
      have := place (j+1) (by omega) (by omega) (by omega)
      rwa [Nat.cast_succ] at this)
  refine Seven.monotone (covers_or p1 (covers_or p2 (covers_or p3 p4))) Set.Subset.rfl (fun w hw => ?_) ?_
  · obtain ⟨n,a,b,d,st,_,f⟩ := hits w hw
    have upe : (clock m M g s.big s.parts).up = up := rfl
    obtain ⟨k,kT,Tk,f⟩ : ∃ k ≤ T, (T ≤ k+up ∨ T ≤ 2*up) ∧ (clock m M g s.big s.parts).wrong Tr w k c.1 := by
      rcases f with f | ⟨e,k,l,f⟩
      · exact ⟨n,b,Or.inl d,f⟩
      · exact ⟨k,by omega,Or.inr (by omega),f⟩
    have low {j : ℕ} (l : k ≤ j+up+2) : B ≤ j := by omega
    have grid {j : ℕ} (l : B ≤ j) (r : j ≤ T) : j/g ∈ I ∧ j/g+1 ∈ I ∧ j/g*g ≤ j ∧ j < j/g*g+g := by
      have a1 := Nat.div_le_div_right (c := g) l
      have a2 := Nat.div_le_div_right (c := g) r
      have a3 := Nat.div_add_mod j g; have a4 := Nat.mod_lt j gp
      rw [mul_comm] at a3
      exact ⟨Finset.mem_Ico.mpr ⟨a1,by omega⟩,Finset.mem_Ico.mpr ⟨by omega,by omega⟩,by omega,by omega⟩
    have plus (i : ℕ) : (i+1)*g = i*g+g := by ring
    rcases cause big mark st f with ⟨j,l,r,z⟩ | ⟨v,l,r,z⟩ | ⟨u,l,r,z⟩ | ⟨u,l,r,z⟩
    · exact Or.inr (Or.inr (Or.inr ⟨j,Finset.mem_Ico.mpr ⟨low r,by omega⟩,z⟩))
    · obtain ⟨_,i,i1,i2⟩ := grid (low (j := v) (by omega)) (by omega)
      refine Or.inr (Or.inl ⟨_,i,lt_of_le_of_lt (count_mono ?_ ?_) z⟩)
      · rw [plus]; omega
      · have : (M+4)*g = (M+3)*g+g := by ring
        rw [plus]; omega
    · obtain ⟨i,_,i1,i2⟩ := grid (low (j := u) (by omega)) (by omega)
      refine Or.inl ⟨_,i,z.trans (count_mono i1 ?_)⟩
      have : (M-3)*g = (M-4)*g+g := by rw [← plus]; congr 1; omega
      omega
    · obtain ⟨_,i,i1,i2⟩ := grid (low (j := u) (by omega)) (by omega)
      refine Or.inr (Or.inr (Or.inl ⟨_,i,Nat.le_zero.mp ((count_mono ?_ ?_).trans z.le)⟩))
      · rw [plus]; omega
      · rw [plus]; omega
  · have f0 := mul_nonneg h.1.le (spread_nonneg nr)
    rw [total,ENNReal.ofReal_add (by unfold cost1; positivity) (by unfold cost2 cost3; positivity),
      ENNReal.ofReal_add (by unfold cost2; positivity) (by unfold cost3; positivity),
      ENNReal.ofReal_add (by unfold cost3; positivity) (by positivity)]
    rfl

end Machine
end
end Cont32
