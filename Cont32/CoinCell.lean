module

public import Cont32.FlagSum

/-! The price of a coin of the clock cell. The stake waits for the second change of the
letter after the anchor. While the hand is not at its last position a change is a fault,
and a small reserve pays for it. At the last position the rule makes both outcomes equally
likely up to the perturbation. -/

@[expose] public section

namespace Cont32
open MeasureTheory Gacs.Paper
open Gacs.Strong (Word Triple Table line localRow)
open Seven (Paths MarkedRule timeMark Rand covers region Region exactly outlay chance speed replace)
open scoped Classical ENNReal
noncomputable section
namespace Machine
variable {m : ℕ} {q : ℕ} {Tr : MarkedRule q} {big : 1 ≤ m} {M g : ℕ} {δ e : ℝ} {R : Rates (bits m q)}

theorem speed_rates (K : Triple (bits m q) → Set (Word (bits m q))) (r : Triple (bits m q)) :
    speed K (rates m Tr big) r = ∑ i : Bool, if move m Tr r i ∈ K r then (2^m/2 : ℝ) else 0 := by
  rw [speed]
  simp only [rates]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq' _ (move m Tr r i)]
  exact if_congr (by simp) rfl rfl

def turns (r : Triple (bits m q)) : Set (Word (bits m q)) := {s | out m s ≠ out m r.2.1}
def shows (j : Bool) (r : Triple (bits m q)) : Set (Word (bits m q)) :=
  {s | out m s ≠ out m r.2.1 ∧ Rand (out m s) = j}

/-- One coin is fair up to the perturbation, wherever the hand is. -/
theorem fair_speed (nr : nearRates (rates m Tr big) R e) (mark : timeMark Tr) {ε b : ℝ} (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1)
    (lo : 1/2+ε/2 ≤ b) (sm : spread m q e ≤ ε/8) (j : Bool) (r : Triple (bits m q)) :
    speed (shows j) R r ≤ b * speed turns R r + spread m q e := by
  have sp : 0 ≤ spread m q e := mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans (nr default default).le)
  have a := (abs_le.mp (Seven.speed_near (shows j) nr r)).2
  have c := (abs_le.mp (Seven.speed_near turns nr r)).1
  change speed _ _ _ - _ ≤ spread m q e at a
  change -spread m q e ≤ _ at c
  have c0 : 0 ≤ speed turns R r := Finset.sum_nonneg fun s _ => R.nonneg r s
  rw [speed_rates] at a c
  by_cases h : hand m r.2.1 + 1 = 2^m
  · have t (i : Bool) : move m Tr r i ∈ turns r := wrap_changes mark r i h
    have k (i : Bool) (ne : i ≠ j) : move m Tr r i ∉ shows j r := by
      rintro ⟨_,z⟩
      rw [out_move,ite_eq_left h,Seven.rand_attach] at z
      exact ne z
    have N1 : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
    have s1 : ∑ i : Bool, (if move m Tr r i ∈ shows j r then (2^m/2 : ℝ) else 0) ≤ 2^m/2 := by
      rw [Finset.sum_eq_single j (fun i _ ne => ite_eq_right (k i ne)) (fun h => absurd (Finset.mem_univ _) h)]
      split
      · exact le_rfl
      · positivity
    simp only [t,ite_true,Fintype.sum_bool] at c
    have c' : 2^m - spread m q e ≤ speed turns R r := by linarith
    have b0 : 0 ≤ b := by linarith
    have := mul_le_mul_of_nonneg_left c' b0
    have p : (1/2+ε/2)*(2^m-spread m q e) ≤ b*(2^m-spread m q e) :=
      mul_le_mul_of_nonneg_right lo (by linarith)
    have q1 : ε ≤ ε*2^m := le_mul_of_one_le_right ε0 N1
    have q2 : ε*spread m q e ≤ 1*spread m q e := mul_le_mul_of_nonneg_right ε1 sp
    nlinarith
  · have k (i : Bool) : move m Tr r i ∉ shows j r := by
      rintro ⟨z,_⟩
      rw [out_move,ite_eq_right h] at z
      exact z rfl
    simp only [k,ite_false,Finset.sum_const_zero] at a
    have : 0 ≤ b * speed turns R r := mul_nonneg (by linarith) c0
    linarith

/-- The same for one slice, with the stake b kept while the letter stays. -/
theorem fair_step (h : smallStep R δ) (nr : nearRates (rates m Tr big) R e) (mark : timeMark Tr) {ε b : ℝ}
    (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1) (lo : 1/2+ε/2 ≤ b) (sm : spread m q e ≤ ε/8) (j : Bool)
    (r : Triple (bits m q)) (armed : Prop) :
    ∑ s, (discretize R h).entry r s *
      (if armed ∧ out m s ≠ out m r.2.1 then (if Rand (out m s) = j then 1 else 0) else b) ≤ b + δ*spread m q e := by
  have sp : 0 ≤ spread m q e := mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans (nr default default).le)
  have one := (discretize R h).total r
  by_cases a : armed
  swap
  · simp only [a,false_and,ite_false,← Finset.sum_mul,one,one_mul]
    exact le_add_of_nonneg_right (mul_nonneg h.1.le sp)
  have p1 := Seven.chance_slice (shows j) R h (fun r (a : out m r.2.1 ≠ out m r.2.1 ∧ _) => a.1 rfl) r
  have p2 := Seven.chance_slice turns R h (fun r (a : out m r.2.1 ≠ out m r.2.1) => a rfl) r
  have split (s) : (discretize R h).entry r s *
      (if armed ∧ out m s ≠ out m r.2.1 then (if Rand (out m s) = j then 1 else 0) else b) =
      (if s ∈ shows j r then (discretize R h).entry r s else 0) +
        (b*(discretize R h).entry r s - b*(if s ∈ turns r then (discretize R h).entry r s else 0)) := by
    simp only [a,true_and,shows,turns,Set.mem_ofPred_eq]
    by_cases x : out m s ≠ out m r.2.1 <;> by_cases y : Rand (out m s) = j <;> simp [x,y] <;> ring
  simp only [split]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,one,
    ← Finset.sum_filter,← Finset.sum_filter]
  change chance (shows j) _ r + (b*1-b*chance turns _ r) ≤ _
  rw [p1,p2]
  have := mul_le_mul_of_nonneg_left (fair_speed (R := R) nr mark ε0 ε1 lo sm j r) h.1.le
  linarith

/-! ### The stake -/

variable (m) (x : ℤ) (j : Bool) (A H z : ℕ) (b ρ : ℝ)

def turned (n : ℕ) (w : Paths (bits m q)) : Prop := out m (w (n+1) x) ≠ out m (w n x)
def turnsIn (n : ℕ) (w : Paths (bits m q)) : ℕ := ∑ i ∈ Finset.Ico A n, if turned m x i w then 1 else 0
def level (n : ℕ) : ℝ := b - (min (n-A) H : ℕ)*ρ

/-- The stake: level while the z-th change after A is awaited, then the outcome. -/
def stake : ℕ → Paths (bits m q) → ℝ
  | 0, _ => b
  | n+1, w => if A ≤ n ∧ n < A+H ∧ turnsIn m x A n w ≤ z then
      (if turnsIn m x A n w = z ∧ turned m x n w then (if Rand (out m (w (n+1) x)) = j then 1 else 0)
        else level A H b ρ (n+1)) else stake n w

variable {m x j A H z b ρ} {w v : Paths (bits m q)} {n : ℕ}

theorem turnsIn_known (h : ∀ i ≤ n, w i x = v i x) : turnsIn m x A n w = turnsIn m x A n v := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have := (Finset.mem_Ico.mp hi).2
  rw [turned,turned,h i (by omega),h (i+1) (by omega)]

theorem stake_known (h : ∀ i ≤ n, w i x = v i x) : stake m x j A H z b ρ n w = stake m x j A H z b ρ n v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have t : turned m x n w = turned m x n v := by rw [turned,turned,h n (by omega),h (n+1) le_rfl]
    have k : turnsIn m x A n w = turnsIn m x A n v := turnsIn_known fun i l => h i (by omega)
    simp only [stake,t,k,ih fun i l => h i (by omega),h (n+1) le_rfl]

theorem turnsIn_succ (l : A ≤ n) : turnsIn m x A (n+1) w = turnsIn m x A n w + if turned m x n w then 1 else 0 := by
  rw [turnsIn,Finset.sum_Ico_succ_top l]; rfl

theorem stake_level (l : n ≤ A+H) (c : turnsIn m x A n w ≤ z) : stake m x j A H z b ρ n w = level A H b ρ n := by
  induction n with
  | zero => simp [stake,level]
  | succ n ih =>
    by_cases a : A ≤ n
    · rw [turnsIn_succ a] at c
      rw [stake,ite_eq_left ⟨a,by omega,by omega⟩,ite_eq_right]
      rintro ⟨e,t⟩
      rw [ite_eq_left t] at c; omega
    · rw [stake,ite_eq_right (by omega)]
      have : turnsIn m x A n w = 0 := by rw [turnsIn,Finset.Ico_eq_empty (by omega)]; rfl
      rw [ih (by omega) (by omega),level,level,show n-A = 0 by omega,show n+1-A = 0 by omega]

/-- Once the outcome is j the stake is worth one for good. -/
theorem stake_pays {p : ℕ} (l : A ≤ p) (r : p < A+H) (c : turnsIn m x A p w = z) (t : turned m x p w)
    (o : Rand (out m (w (p+1) x)) = j) (h : p+1 ≤ n) : stake m x j A H z b ρ n w = 1 := by
  induction n, h using Nat.le_induction with
  | base => rw [stake,ite_eq_left ⟨l,r,c.le⟩,ite_eq_left ⟨c,t⟩,ite_eq_left o]
  | succ n h ih =>
    have : z+1 ≤ turnsIn m x A n w := by
      calc z+1 = turnsIn m x A (p+1) w := by rw [turnsIn_succ l,ite_eq_left t,c]
        _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico le_rfl h)
    rw [stake,ite_eq_right (by omega),ih]

theorem level_step (a : A ≤ n) (r : n < A+H) : level A H b ρ n = level A H b ρ (n+1) + ρ := by
  rw [level,level,show min (n+1-A) H = min (n-A) H + 1 by omega]
  push_cast; ring

variable (h : smallStep R δ)

theorem outlay_letter (P : Table (bits m q)) (r : Triple (bits m q)) (s : Word (bits m q)) :
    outlay (exactly P) r {s} = ENNReal.ofReal (P.entry r s) := by
  rw [Seven.outlay_exact]; congr 1; simp [Gacs.Strong.mass]

/-- The stake is fair. -/
theorem stake_toss (nr : nearRates (rates m Tr big) R e) (mark : timeMark Tr) {ε : ℝ}
    (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1) (sm : spread m q e ≤ ε/8) (room : H*(δ*spread m q e) ≤ ε/2)
    {V : Region} (inV : ∀ n, A ≤ n → n < A+H → (x,(n:Time)+1) ∈ V) :
    Toss (exactly (discretize R h)) V (fun _ => V) (ENNReal.ofReal (1/2+ε)) (ENNReal.ofReal (1/2+ε))
      (fun n w => ENNReal.ofReal (stake m x j A H z (1/2+ε) (δ*spread m q e) n w)) := by
  have sp : 0 ≤ spread m q e := mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans (nr default default).le)
  have ρ0 : 0 ≤ δ*spread m q e := mul_nonneg h.1.le sp
  have lev (n : ℕ) : 1/2+ε/2 ≤ level A H (1/2+ε) (δ*spread m q e) n ∧ level A H (1/2+ε) (δ*spread m q e) n ≤ 1/2+ε := by
    have a : ((min (n-A) H:ℕ):ℝ) ≤ H := by exact_mod_cast min_le_right _ _
    have := mul_le_mul_of_nonneg_right a ρ0
    have : 0 ≤ ((min (n-A) H:ℕ):ℝ)*(δ*spread m q e) := by positivity
    rw [level]; constructor <;> linarith
  have sup : Seven.uses V (fun n (w : Paths (bits m q)) => ENNReal.ofReal (stake m x j A H z (1/2+ε) (δ*spread m q e) n w)) := by
    intro n w v rows new
    by_cases a : A ≤ n ∧ n < A+H
    · have c := new x (inV n a.1 a.2)
      refine congrArg _ (stake_known fun i l => ?_)
      rcases l.lt_or_eq with l | rfl
      · rw [rows i (by omega)]
      · exact c
    · have : ∀ u : Paths (bits m q), stake m x j A H z (1/2+ε) (δ*spread m q e) (n+1) u = stake m x j A H z (1/2+ε) (δ*spread m q e) n u :=
        fun u => by rw [stake,ite_eq_right (fun k => a ⟨k.1,k.2.1⟩)]
      simp only [this]
      exact congrArg _ (stake_known fun i l => by rw [rows i l])
  refine ⟨fun n => ?_,fun _ => rfl,sup,fun n w u u' k => ?_,fun n w => ?_⟩
  · refine ENNReal.measurable_ofReal.comp ?_
    let f : (Fin (n+1) → Word (bits m q)) → ℝ := fun y =>
      stake m x j A H z (1/2+ε) (δ*spread m q e) n fun i _ => if l : i < n+1 then y ⟨i,l⟩ else default
    have e : stake m x j A H z (1/2+ε) (δ*spread m q e) n = fun w => f fun i => w i x := by
      funext w
      refine stake_known fun i l => ?_
      simp [show i < n+1 by omega]
    rw [e]
    exact (measurable_of_finite f).comp (measurable_pi_iff.mpr fun i => Gacs.Strong.read_point _ _)
  · refine sup n _ _ (fun i l => (Seven.old w u l).trans (Seven.old w u' l).symm) fun y hy => ?_
    rw [Seven.new,Seven.new]; exact k y hy
  · have past (u) : stake m x j A H z (1/2+ε) (δ*spread m q e) n (replace n w u) = stake m x j A H z (1/2+ε) (δ*spread m q e) n w :=
      stake_known fun i l => by rw [Seven.old w u l]
    by_cases a : A ≤ n ∧ n < A+H ∧ turnsIn m x A n w ≤ z
    swap
    · refine Or.inl fun u => ?_
      have : turnsIn m x A n (replace n w u) = turnsIn m x A n w := turnsIn_known fun i l => by rw [Seven.old w u l]
      rw [← past u]
      exact congrArg _ (by rw [stake,ite_eq_right (by rwa [this])])
    · refine Or.inr ⟨rfl,x,fun s => ENNReal.ofReal (if turnsIn m x A n w = z ∧ out m s ≠ out m (w n x) then
        (if Rand (out m s) = j then 1 else 0) else level A H (1/2+ε) (δ*spread m q e) (n+1)),inV n a.1 a.2.1,fun u => ?_,?_⟩
      · have t : turnsIn m x A n (replace n w u) = turnsIn m x A n w := turnsIn_known fun i l => by rw [Seven.old w u l]
        refine congrArg _ ?_
        rw [stake,ite_eq_left (by rwa [t]),t]
        simp only [turned,Seven.old w u le_rfl,Seven.new]
      · have l1 := lev (n+1)
        have fr := fair_step h nr mark ε0 ε1 l1.1 sm j (localRow line w n x) (turnsIn m x A n w = z)
        rw [stake_level (by omega) a.2.2,level_step a.1 a.2.1]
        refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal fr)
        rw [ENNReal.ofReal_sum_of_nonneg fun s _ => mul_nonneg ((discretize R h).range _ s).1 (by
          split
          · split <;> norm_num
          · linarith)]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [outlay_letter,ENNReal.ofReal_mul ((discretize R h).range _ s).1,center]
        congr!

/-! ### The coin test -/

open Cell in
/-- In a quiet window the coin that is read is the outcome of the stake. -/
theorem coin_read {C : Cell} {w : Paths (C.raw q)} {x : ℤ} {t u v : Time} (hx : quiet C Tr w x t)
    (d : Ten.dates12 (Ten.base q) (dwell C.lo C.up (by have := C.pos; omega) C.ordered) (mark C Tr w) x t u v) :
    ∃ p : ℕ, v = p+1 ∧ ⌊t⌋₊ ≤ p ∧ p < ⌊t⌋₊+2*C.up ∧ C.shown w (p+1) x ≠ C.shown w p x ∧
      (∑ i ∈ Finset.Ico ⌊t⌋₊ p, if C.shown w (i+1) x ≠ C.shown w i x then 1 else 0) = if t = 0 then 0 else 1 := by
  obtain ⟨f,_,sv,b⟩ := d
  obtain ⟨n,rfl⟩ := switches_integer (held_discrete _) sv.2.1
  have n0 : 0 < n := by exact_mod_cast zero_le.trans_lt sv.1
  obtain ⟨p,rfl⟩ : ∃ p, n = p+1 := ⟨n-1,by omega⟩
  have ptop : p+1 ≤ ⌊t⌋₊+2*C.up := by
    have := Nat.floor_mono b
    rwa [Nat.floor_natCast,show t+2*(dwell C.lo C.up _ C.ordered).upper = t+((2*C.up:ℕ):Time) by push_cast; rfl,
      Nat.floor_add_natCast zero_le] at this
  have act (k : ℕ) (i : ⌊t⌋₊ ≤ k) (j : k ≤ p+1) : Ten.active C.up t k := by
    have c := C.pos; have d := C.ordered
    refine ⟨(Nat.lt_floor_add_one t).trans_le ?_,?_⟩
    · exact_mod_cast (show ⌊t⌋₊+1 ≤ k+2*C.up by omega)
    · refine (show (k:Time) ≤ (p+1:ℕ) by exact_mod_cast j).trans (b.trans ?_)
      exact add_le_add_right (mul_le_mul_left (by norm_num) _) t
  have diff (k : ℕ) (i : ⌊t⌋₊ ≤ k) (j : k ≤ p) (z : switch (mark C Tr w) x ((k+1:ℕ):Time)) :
      C.shown w (k+1) x ≠ C.shown w k x := by
    rw [Nat.cast_succ] at z
    have ne := (Seven.grid_switch _ x k).mp z
    intro e
    apply ne
    rw [rows,rows,decide_eq_false (hx _ (act k i (by omega))),decide_eq_false (hx _ (act (k+1) (by omega) (by omega))),e]
  have flat {s v : Time} (sv : Seven.nextSwitch (mark C Tr w) x s v) (k : ℕ) (i : ⌊s⌋₊ ≤ k) (j : ((k+1:ℕ):Time) < v) :
      C.shown w (k+1) x = C.shown w k x :=
    shown_of_rows ((calm sv (by omega) j).trans (calm sv i ((by exact_mod_cast k.lt_succ_self : (k:Time) < (k+1:ℕ)).trans j)).symm)
  split at f
  · rename_i z
    obtain ⟨rfl,_⟩ := z
    subst f
    refine ⟨p,by push_cast; rfl,by simp,by omega,diff p (by simp) le_rfl sv.2.1,?_⟩
    rw [ite_eq_left rfl]
    refine Finset.sum_eq_zero fun i hi => ite_eq_right (not_not.mpr ?_)
    obtain ⟨a,b⟩ := Finset.mem_Ico.mp hi
    exact flat sv i a (by exact_mod_cast (show i+1 < p+1 by omega))
  · rename_i z
    have t0 : t ≠ 0 := by
      rintro rfl
      exact z ⟨rfl,by have := hx.present (t := 0) (act _ le_rfl (by simp)); exact this⟩
    obtain ⟨u,rfl⟩ := switches_integer (held_discrete _) f.2.1
    have tu : ⌊t⌋₊ < u := (Nat.floor_lt zero_le).mpr f.1
    obtain ⟨u,rfl⟩ : ∃ k, u = k+1 := ⟨u-1,by omega⟩
    have up : u+1 < p+1 := by exact_mod_cast sv.1
    refine ⟨p,by push_cast; rfl,by omega,by omega,diff p (by omega) le_rfl sv.2.1,?_⟩
    rw [ite_eq_right t0,Finset.sum_eq_single u]
    · exact ite_eq_left (diff u (by omega) (by omega) f.2.1)
    · intro i hi ne
      obtain ⟨a,b⟩ := Finset.mem_Ico.mp hi
      refine ite_eq_right (not_not.mpr ?_)
      by_cases l : i < u
      · exact flat f i a (by exact_mod_cast (show i+1 < u+1 by omega))
      · exact flat sv i (by rw [Nat.floor_natCast]; omega) (by exact_mod_cast (show i+1 < p+1 by omega))
    · intro h; exact absurd (Finset.mem_Ico.mpr ⟨by omega,by omega⟩) h

theorem coin_paid (s : Slice M g δ) (nr : nearRates (rates m Tr big) R e) (mark : timeMark Tr) {ε : ℝ}
    (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1) (sm : spread m q e ≤ ε/8)
    (room : (2*((M+4)*g) : ℕ)*(δ*spread m q e) ≤ ε/2) (a : Word (q+1)) (j : Bool) (x : ℤ) (t : Time) :
    tossed (exactly (discretize R h)) {z | z.1 = x ∧ t < z.2 ∧ z.2 ≤ t+3*(clock m M g s.big s.parts).up}
      (ENNReal.ofReal (1/2+ε)) (ENNReal.ofReal (1/2+ε))
      {w | (w 0 = fun _ => init m a) ∧ Ten.violation (Ten.base q) (Ten.baseTr Tr) 1
        (dwell (clock m M g s.big s.parts).lo (clock m M g s.big s.parts).up
          (by have := (clock m M g s.big s.parts).pos; omega) (clock m M g s.big s.parts).ordered)
        (Cell.mark (clock m M g s.big s.parts) Tr w) x t (.rand j)} := by
  have T := stake_toss (Tr := Tr) (x := x) (j := j) (A := ⌊t⌋₊) (H := 2*((M+4)*g)) (z := if t = 0 then 0 else 1) h nr mark ε0 ε1 sm room
    (V := {z | z.1 = x ∧ t < z.2 ∧ z.2 ≤ t+3*(clock m M g s.big s.parts).up}) (fun n a b => by
      refine ⟨rfl,(Nat.lt_floor_add_one t).trans_le (by change (⌊t⌋₊:Time)+1 ≤ (n:Time)+1; gcongr),?_⟩
      refine (show (n:Time)+1 ≤ ⌊t⌋₊+2*(clock m M g s.big s.parts).up by
        exact_mod_cast (show n+1 ≤ ⌊t⌋₊+2*((M+4)*g) by omega)).trans ?_
      exact add_le_add (Nat.floor_le zero_le) (mul_le_mul_left (by norm_num) _))
  refine ⟨_,T,⌊t⌋₊+2*((M+4)*g)+1,fun n hn w hw => ?_⟩
  obtain ⟨_,cl,u,v,d,o⟩ := hw
  have hx := Cell.quiet_of_clear (y := x) cl (Ten.center_in (by decide) x _)
  obtain ⟨p,rfl,l,r,c,k⟩ := coin_read (m := m) hx d
  have r' : p < ⌊t⌋₊+2*((M+4)*g) := r
  refine (ENNReal.one_le_ofReal).mpr (stake_pays (p := p) l r' ?_ c ?_ (by omega)).ge
  · refine Eq.trans ?_ k
    refine Finset.sum_congr rfl fun i _ => ?_
    exact if_congr Iff.rfl rfl rfl
  · have z := Cell.mark_at (C := clock m M g s.big s.parts) (Tr := Tr) (w := w) (p+1) x
    rw [Nat.cast_succ] at z
    exact (congrArg (Ten.base q).rand z).symm.trans o

end Machine
end
end Cont32
