module

public import Strong32.Trees
public import Strong32.Explain
public import Cont32.Tune

/-! Theorem 3.2 with one fixed rate matrix, step 4. The ground damage in tiles. A tile is one site for one
dwell period. It is dirty if a move which the automaton does not have is made there, or if its clock runs
too fast, too slowly or stops there. The price of a dirty tile is supported on its own site, during its own
and the next period. A flag of the clock cell leaves a dirty tile close by. -/

@[expose] public section

namespace Strong32
open MeasureTheory Cont32 Cont32.Machine Gacs.Paper
open Gacs.Strong (Word Triple Table line localRow)
open Seven (Paths MarkedRule timeMark covers region Region exactly strip)
open scoped Classical ENNReal
noncomputable section
variable {m q : ℕ} (Tr : MarkedRule q) (M g : ℕ)

/-- Rows per tile. -/
def rows (M g : ℕ) : ℕ := (M+4)*g

def dirtyAt (w : Paths (bits m q)) (y : ℤ) (k : ℕ) : Prop :=
  (∃ i ∈ Finset.Ico (k*(M+4)) ((k+1)*(M+4)), 2^m ≤ count m Tr w y (i*g) (i*g+(M-3)*g)) ∨
  (∃ i ∈ Finset.Ico (k*(M+4)) ((k+1)*(M+4)), count m Tr w y (i*g) (i*g+(M+3)*g) < 2^m) ∨
  (∃ i ∈ Finset.Ico (k*(M+4)) ((k+1)*(M+4)), count m Tr w y (i*g) (i*g+g) = 0) ∨
  ∃ j ∈ Finset.Ico (k*rows M g) ((k+1)*rows M g), ¬legal m Tr w y j

def Dirty (w : Paths (bits m q)) : Set Tile := {p | ∃ k : ℕ, p.2 = k ∧ dirtyAt Tr M g w p.1 k}

/-- The places which decide whether a tile is dirty. -/
def hold (p : Tile) : Region := {z | z.1 = p.1 ∧ (p.2:ℝ)*rows M g < z.2 ∧ (z.2:ℝ) ≤ ((p.2:ℝ)+2)*rows M g}

def clash (p q : Tile) : Prop := p.1 = q.1 ∧ |p.2-q.2| ≤ 1

theorem clash_self (p : Tile) : clash p p := ⟨rfl,by simp⟩
theorem clash_symm (p q : Tile) (h : clash p q) : clash q p := ⟨h.1.symm,by rw [abs_sub_comm]; exact h.2⟩
theorem clash_near (p q : Tile) (h : clash p q) : near 1 p q := ⟨by rw [h.1]; simp,by exact_mod_cast h.2⟩

theorem hold_apart {p q : Tile} (h : ¬clash p q) : Disjoint (hold M g p) (hold M g q) := by
  refine Set.disjoint_left.mpr ?_
  rintro ⟨x,t⟩ ⟨a,b,c⟩ ⟨a',b',c'⟩
  dsimp only at a b c a' b' c'
  refine h ⟨a.symm.trans a',abs_le.mpr ⟨?_,?_⟩⟩
  · by_contra n
    have : p.2+2 ≤ q.2 := by omega
    have : (p.2:ℝ)+2 ≤ q.2 := by exact_mod_cast this
    have := mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (α := ℝ) (rows M g))
    linarith
  · by_contra n
    have : q.2+2 ≤ p.2 := by omega
    have : (q.2:ℝ)+2 ≤ p.2 := by exact_mod_cast this
    have := mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (α := ℝ) (rows M g))
    linarith

variable {Tr M g}

theorem hold_end (hg : 0 < g) (k : ℕ) (y : ℤ) : ((y,(((k+2)*rows M g:ℕ):Time)) : ℤ × Time) ∈ hold M g (y,(k:ℤ)) := by
  have : (0:ℝ) < rows M g := by exact_mod_cast Nat.mul_pos (show 0 < M+4 by omega) hg
  refine ⟨rfl,?_,?_⟩
  · push_cast; nlinarith
  · push_cast; rfl

/-- Two tiles which clash have a common place. -/
theorem clash_meet (hg : 0 < g) {k l : ℕ} {y z : ℤ} (h : clash (y,(k:ℤ)) (z,(l:ℤ))) :
    ¬Disjoint (hold M g (y,(k:ℤ))) (hold M g (z,(l:ℤ))) := by
  have r0 : (0:ℝ) < rows M g := by exact_mod_cast Nat.mul_pos (show 0 < M+4 by omega) hg
  obtain ⟨e,h⟩ := h
  dsimp only at e h
  subst e
  rw [abs_le] at h
  refine Set.not_disjoint_iff.mpr ?_
  rcases le_total k l with c|c
  · refine ⟨_,hold_end hg k y,rfl,?_,?_⟩
    · have : (l:ℝ) ≤ k+1 := by exact_mod_cast (show (l:ℤ) ≤ k+1 by omega)
      push_cast; nlinarith [mul_nonneg (sub_nonneg.mpr this) r0.le]
    · have : (k:ℝ) ≤ l := by exact_mod_cast c
      push_cast; nlinarith [mul_nonneg (sub_nonneg.mpr this) r0.le]
  · refine ⟨_,⟨rfl,?_,?_⟩,hold_end hg l y⟩
    · have : (k:ℝ) ≤ l+1 := by exact_mod_cast (show (k:ℤ) ≤ l+1 by omega)
      push_cast; nlinarith [mul_nonneg (sub_nonneg.mpr this) r0.le]
    · have : (l:ℝ) ≤ k := by exact_mod_cast c
      push_cast; nlinarith [mul_nonneg (sub_nonneg.mpr this) r0.le]

/-- The price of a dirty tile. -/
def leaf (m M g : ℕ) (f : ℝ) : ℝ :=
  (M+4:ℕ)*cost1 m M + ((M+4:ℕ)*cost2 m M + ((M+4:ℕ)*cost3 m M + (rows M g:ℕ)*f))

section
variable {big : 1 ≤ m} {δ e : ℝ} {R : Rates (bits m q)}
variable (h : smallStep R δ) (s : Slice M g δ) (nr : Near Tr big R M e)

include s nr in
theorem leaf_paid (p : Tile) : covers (exactly (discretize R h)) (hold M g p) {w | p ∈ Dirty Tr M g w}
    (ENNReal.ofReal (leaf m M g (δ*spread m q e))) := by
  have gp := s.parts
  by_cases pos : 0 ≤ p.2
  swap
  · refine Seven.monotone (Seven.impossible _ ∅ 0) (Set.empty_subset _) ?_ zero_le
    rintro w ⟨k,e,_⟩
    omega
  obtain ⟨k,hk⟩ := Int.eq_ofNat_of_zero_le pos
  have kr : (p.2:ℝ) = k := by exact_mod_cast hk
  have place (d : ℕ) (a : k*rows M g < d) (b : d ≤ (k+2)*rows M g) : (p.1,(d:Time)) ∈ hold M g p := by
    refine ⟨rfl,?_,?_⟩
    · rw [kr]; change _ < ((d:ℕ):ℝ); exact_mod_cast a
    · rw [kr]; change ((d:ℕ):ℝ) ≤ _; exact_mod_cast b
  let I := Finset.Ico (k*(M+4)) ((k+1)*(M+4))
  have cI : I.card ≤ M+4 := by rw [Nat.card_Ico]; exact le_of_eq (by rw [add_mul]; omega)
  have mI {i} (hi : i ∈ I) : k*rows M g ≤ i*g ∧ i*g+g ≤ (k+1)*rows M g := by
    obtain ⟨a,b⟩ := Finset.mem_Ico.mp hi
    have := Nat.mul_le_mul_right g a
    have := Nat.mul_le_mul_right g (show i+1 ≤ (k+1)*(M+4) from b)
    unfold rows
    constructor <;> linarith
  have strips (l : ℕ) (hl : l ≤ rows M g) : ∀ i ∈ I, strip p.1 (i*g) l ⊆ hold M g p := by
    rintro i hi ⟨y,t⟩ ⟨rfl,j,jl,rfl⟩
    obtain ⟨a,b⟩ := mI hi
    have := place (i*g+j+1) (by omega) (by
      have : (k+2)*rows M g = (k+1)*rows M g+rows M g := by ring
      omega)
    convert this using 2
    push_cast; ring
  have wide3 : (M-3)*g ≤ rows M g := Nat.mul_le_mul_right _ (by omega)
  have wide3' : (M+3)*g ≤ rows M g := Nat.mul_le_mul_right _ (by omega)
  have wide1 : g ≤ rows M g := Nat.le_mul_of_pos_left _ (by omega)
  have p1 := family I (Real.exp_nonneg _) cI (fun i _ => fast_paid h s nr p.1 (i*g)) (strips _ wide3)
  have p2 := family I (Real.exp_nonneg _) cI (fun i _ => slow_paid h s nr p.1 (i*g)) (strips _ wide3')
  have p3 := family I (Real.exp_nonneg _) cI (fun i _ => idle_paid h s nr p.1 (i*g)) (strips _ wide1)
  have p4 := family (V := hold M g p) (Finset.Ico (k*rows M g) ((k+1)*rows M g))
    (mul_nonneg h.1.le (spread_nonneg nr)) (n := rows M g) (by rw [Nat.card_Ico,add_mul]; omega)
    (fun j _ => illegal_paid h nr p.1 j) (fun j hj z hz => by
      obtain ⟨a,b⟩ := Finset.mem_Ico.mp hj
      rw [show z = _ from hz]
      have := place (j+1) (by omega) (by
        have : (k+2)*rows M g = (k+1)*rows M g+rows M g := by ring
        omega)
      rwa [Nat.cast_succ] at this)
  refine Seven.monotone (covers_or p1 (covers_or p2 (covers_or p3 p4))) Set.Subset.rfl ?_ ?_
  · rintro w ⟨l,e,d⟩
    obtain rfl : l = k := by omega
    rcases d with ⟨i,a,b⟩|⟨i,a,b⟩|⟨i,a,b⟩|⟨i,a,b⟩
    · exact .inl ⟨i,a,b⟩
    · exact .inr (.inl ⟨i,a,b⟩)
    · exact .inr (.inr (.inl ⟨i,a,b⟩))
    · exact .inr (.inr (.inr ⟨i,a,b⟩))
  · have f0 := mul_nonneg h.1.le (spread_nonneg nr)
    rw [leaf,ENNReal.ofReal_add (by unfold cost1; positivity) (by unfold cost2 cost3; positivity),
      ENNReal.ofReal_add (by unfold cost2; positivity) (by unfold cost3; positivity),
      ENNReal.ofReal_add (by unfold cost3; positivity) (by positivity)]
    rfl
end

/-- A flag in the window of anchor p leaves a dirty tile at the same site a few periods earlier. -/
theorem flag_dirty {hM : 16000004 ≤ M} {hg : 0 < g} (big : 1 ≤ m) (mark : timeMark Tr)
    {w : Paths (bits m q)} (p : Ten.Point)
    (hw : w ∈ Ten.hits (Moved.Gacs.Paper.Ten.bottomSize (clock m M g hM hg).ground)
      (Moved.Gacs.Paper.Ten.marks (clock m M g hM hg).ground Tr) p) :
    ∃ K : ℕ, dirtyAt Tr M g w p.1 K ∧ -p.2 < K*rows M g+4*rows M g+4 ∧ (K:ℝ)*rows M g ≤ -p.2+rows M g := by
  set up := (M+4)*g with hup
  have upg : 20*g ≤ up := Nat.mul_le_mul_right _ (by omega)
  let T := ⌊-p.2⌋₊
  obtain ⟨z,⟨a,b⟩,y,d,rfl,f⟩ := hw
  change Gacs.Restore.slab ((1:ℕ):ℤ) p.1 y at a
  simp only [Gacs.Restore.slab,Nat.cast_one] at a
  obtain rfl : y = p.1 := by omega
  have f : (clock m M g hM hg).flag Tr w ⌊d⌋₊ p.1 := of_decide_eq_true f
  have lo : p.2 ≤ -(d:ℝ) := b.1
  have hi : -(d:ℝ) < p.2+(up:ℝ) := b.2
  have dT : (d:ℝ) ≤ -p.2 := by linarith
  have nT : ⌊d⌋₊ ≤ T := Nat.le_floor ((show ((⌊d⌋₊:ℕ):ℝ) ≤ d by exact_mod_cast Nat.floor_le (zero_le : 0 ≤ d)).trans dT)
  have t0 : 0 ≤ -p.2 := d.coe_nonneg.trans dT
  have Tn : T ≤ ⌊d⌋₊+up := by
    have : (d:ℝ) < ⌊d⌋₊+1 := by exact_mod_cast Nat.lt_floor_add_one d
    have := (Nat.floor_lt t0).mpr (show -p.2 < ((⌊d⌋₊+up+1:ℕ):ℝ) by push_cast; linarith)
    change T < _ at this
    omega
  have Tτ : (T:ℝ) ≤ -p.2 := Nat.floor_le t0
  have τT : -p.2 < T+1 := Nat.lt_floor_add_one _
  suffices H : ∃ K : ℕ, dirtyAt Tr M g w p.1 K ∧ T ≤ K*up+4*up+3 ∧ K*up ≤ T+up by
    obtain ⟨K,x,y,z⟩ := H
    refine ⟨K,x,?_,?_⟩
    · have : (T:ℝ) ≤ K*up+4*up+3 := by exact_mod_cast y
      change _ < (K:ℝ)*up+4*up+4
      linarith
    · have : (K:ℝ)*up ≤ T+up := by exact_mod_cast z
      change (K:ℝ)*up ≤ _+(up:ℝ)
      linarith
  obtain ⟨st,_,f⟩ := f
  obtain ⟨k,kT,Tk,f⟩ : ∃ k ≤ T, T ≤ k+2*up ∧ (clock m M g hM hg).wrong Tr w k p.1 := by
    rcases f with f | ⟨e,k,l,f⟩
    · exact ⟨_,nT,by omega,f⟩
    · have l : k < up := l
      have e : ⌊d⌋₊ = up := e
      exact ⟨k,by omega,by omega,f⟩
  have plus (i : ℕ) : (i+1)*g = i*g+g := by ring
  have grid (j : ℕ) : j/g*g ≤ j ∧ j < j/g*g+g := by
    have a3 := Nat.div_add_mod j g; have a4 := Nat.mod_lt j hg
    rw [mul_comm] at a3
    constructor <;> omega
  have part (i : ℕ) : i ∈ Finset.Ico (i/(M+4)*(M+4)) ((i/(M+4)+1)*(M+4)) ∧ i/(M+4)*up ≤ i*g ∧ i*g+g ≤ i/(M+4)*up+up := by
    have a3 := Nat.div_add_mod i (M+4); have a4 := Nat.mod_lt i (show 0 < M+4 by omega)
    rw [mul_comm] at a3
    have c1 : i/(M+4)*(M+4) ≤ i := by omega
    have c2 : i+1 ≤ (i/(M+4)+1)*(M+4) := by rw [Nat.succ_mul]; omega
    refine ⟨Finset.mem_Ico.mpr ⟨c1,c2⟩,?_,?_⟩
    · have := Nat.mul_le_mul_right g c1
      rw [hup]; linarith
    · have := Nat.mul_le_mul_right g c2
      rw [hup]; linarith
  rcases cause big mark st f with ⟨j,l,r,z⟩ | ⟨v,l,r,z⟩ | ⟨u,l,r,z⟩ | ⟨u,l,r,z⟩
  · have a3 := Nat.div_add_mod j up; have a4 := Nat.mod_lt j (show 0 < up by omega)
    rw [mul_comm] at a3
    refine ⟨j/up,.inr (.inr (.inr ⟨j,Finset.mem_Ico.mpr ⟨?_,?_⟩,z⟩)),by omega,by omega⟩
    · change j/up*up ≤ j; omega
    · change j < (j/up+1)*up; rw [Nat.succ_mul]; omega
  · obtain ⟨i1,i2⟩ := grid v
    obtain ⟨c1,c2,c3⟩ := part (v/g+1)
    refine ⟨_,.inr (.inl ⟨_,c1,lt_of_le_of_lt (count_mono ?_ ?_) z⟩),?_,?_⟩
    · rw [plus]; omega
    · have : (M+4)*g = (M+3)*g+g := by ring
      rw [plus]; omega
    · rw [plus] at c2 c3; omega
    · rw [plus] at c2 c3; omega
  · obtain ⟨i1,i2⟩ := grid u
    obtain ⟨c1,c2,c3⟩ := part (u/g)
    refine ⟨_,.inl ⟨_,c1,z.trans (count_mono i1 ?_)⟩,by omega,by omega⟩
    have : (M-3)*g = (M-4)*g+g := by rw [← plus]; congr 1; omega
    omega
  · obtain ⟨i1,i2⟩ := grid u
    obtain ⟨c1,c2,c3⟩ := part (u/g+1)
    refine ⟨_,.inr (.inr (.inl ⟨_,c1,Nat.le_zero.mp ((count_mono ?_ ?_).trans z.le)⟩)),?_,?_⟩ <;>
      (simp only [plus] at c2 c3 ⊢; omega)

end
end Strong32
#print axioms Strong32.leaf_paid
#print axioms Strong32.flag_dirty
