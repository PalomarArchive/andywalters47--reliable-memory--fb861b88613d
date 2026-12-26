module

public import FullStatement
public import Gacs.Strong.Redraw

/-! The ring sentence as printed on p. 21 ("at time t, the probability of
forgetting it at time t is bounded by ε^h0(N,c₂)", no time factor) is false for
every table, field and choice of constants. On a finite ring two starting rows
are forgotten in the long run, so some message is wrong half of the time. -/

@[expose] public section

namespace Gacs.Strong.Full
open MeasureTheory
open scoped Classical
noncomputable section

variable {q d N : ℕ}

abbrev Conf (N q : ℕ) := ZMod N → Word q

section Chain
variable [NeZero N] (Q : Table q)

def kernel (x y : Conf N q) : ℝ := ∏ i, Q.entry (x (i-1),x i,x (i+1)) (y i)

def back (f : Conf N q → ℝ) (x : Conf N q) : ℝ := ∑ y, kernel Q x y * f y

theorem kernel_sum (x : Conf N q) : ∑ y, kernel Q x y = 1 := by
  unfold kernel
  rw [← Fintype.prod_sum (fun i (a : Word q) => Q.entry (x (i-1),x i,x (i+1)) a)]
  exact Finset.prod_eq_one fun i _ => Q.total _

/-- One step back brings all values closer together. -/
theorem squeeze {g : ℝ} (g0 : 0 ≤ g) (low : ∀ x y : Conf N q, g ≤ kernel Q x y) {f : Conf N q → ℝ}
    {D : ℝ} (h : ∀ x y, f x - f y ≤ D) (x y : Conf N q) :
    back Q f x - back Q f y ≤ (1-g) * D := by
  obtain ⟨lo,hlo⟩ := Finite.exists_min f
  obtain ⟨hi,hhi⟩ := Finite.exists_max f
  have up : back Q f x ≤ f hi - g*(f hi - f lo) := by
    have a : ∑ z, kernel Q x z * (f hi - f z) = f hi - back Q f x := by
      simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,kernel_sum,one_mul]; rfl
    have b : g*(f hi - f lo) ≤ ∑ z, kernel Q x z * (f hi - f z) :=
      (mul_le_mul_of_nonneg_right (low x lo) (sub_nonneg.mpr (hhi lo))).trans
        (Finset.single_le_sum (f := fun z => kernel Q x z * (f hi - f z))
          (fun z _ => mul_nonneg (g0.trans (low x z)) (sub_nonneg.mpr (hhi z))) (Finset.mem_univ lo))
    linarith
  have down : f lo ≤ back Q f y := by
    have a : ∑ z, kernel Q y z * f lo = f lo := by rw [← Finset.sum_mul,kernel_sum,one_mul]
    rw [← a]
    exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hlo z) (g0.trans (low y z))
  have g1 : g ≤ 1 := by
    rw [← kernel_sum Q lo]
    exact (low lo lo).trans (Finset.single_le_sum (f := kernel Q lo)
      (fun z _ => g0.trans (low lo z)) (Finset.mem_univ lo))
  have := mul_le_mul_of_nonneg_left (h hi lo) (sub_nonneg.mpr g1)
  linarith

theorem squeeze_all {g : ℝ} (g0 : 0 ≤ g) (low : ∀ x y : Conf N q, g ≤ kernel Q x y)
    {f : Conf N q → ℝ} (h : ∀ x y, f x - f y ≤ 1) (n : ℕ) :
    ∀ x y, (back Q)^[n] f x - (back Q)^[n] f y ≤ (1-g)^n := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    intro x y
    rw [Function.iterate_succ_apply',pow_succ']
    exact squeeze Q g0 low ih x y

variable {Q} {a : Word q} {μ : Measure (Path (ZMod N) q)}

def avg (μ : Measure (Path (ZMod N) q)) (n : ℕ) (f : Conf N q → ℝ) : ℝ :=
  ∑ x, μ.real {w | w n = x} * f x

theorem row_meas (n : ℕ) (x : Conf N q) : MeasurableSet {w : Path (ZMod N) q | w n = x} :=
  measurableSet_eq_fun (measurable_pi_apply n) measurable_const

theorem next_row (r : Runs (ring N) Q a μ) (n : ℕ) (y : Conf N q) :
    μ.real {w | w (n+1) = y} = ∑ x, μ.real {w | w n = x} * kernel Q x y := by
  have := r.1
  have split : {w : Path (ZMod N) q | w (n+1) = y} =
      ⋃ x ∈ (Finset.univ : Finset (Conf N q)), {w | w n = x} ∩ output n Finset.univ y := by
    ext w
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_inter_iff,output,Finset.mem_univ,
      forall_true_left,exists_prop,true_and]
    exact ⟨fun h => ⟨w n,rfl,fun i => congrFun h i⟩,fun ⟨_,_,h⟩ => funext h⟩
  rw [split,measureReal_biUnion_finset]
  · refine Finset.sum_congr rfl fun x _ => ?_
    exact frozen r n Finset.univ y _ ⟨row_meas n x,fun w u e h => by
      simp only [Set.mem_ofPred_eq] at h ⊢; rw [← e n le_rfl,h]⟩ (fun i => (x (i-1),x i,x (i+1)))
      fun w h i _ => by simp only [Set.mem_ofPred_eq] at h; simp only [localRow,ring,h]
  · intro x _ z _ ne
    exact Set.disjoint_left.mpr fun w h k => ne (h.1.symm.trans k.1)
  · exact fun x _ => (row_meas n x).inter (measurable_output _ _ _)

theorem avg_step (r : Runs (ring N) Q a μ) (n : ℕ) (f : Conf N q → ℝ) :
    avg μ (n+1) f = avg μ n (back Q f) := by
  simp only [avg,next_row r,back,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem avg_start (r : Runs (ring N) Q a μ) (n : ℕ) (f : Conf N q → ℝ) :
    avg μ n f = (back Q)^[n] f (fun _ => a) := by
  have := r.1
  induction n generalizing f with
  | zero =>
    have one : μ.real {w | w 0 = fun _ => a} = 1 := by
      have e : μ {w | w 0 = fun _ => a} = μ Set.univ :=
        measure_congr (Filter.eventuallyEqSet_iff.mpr (r.2.1.mono fun w h => ⟨fun _ => trivial,fun _ => h⟩))
      rw [Measure.real,e,measure_univ,ENNReal.toReal_one]
    rw [avg,Finset.sum_eq_single (fun _ => a)]
    · rw [one,one_mul]; rfl
    · intro x _ ne
      have : μ {w | w 0 = x} = 0 := by
        refine measure_mono_null ?_ (ae_iff.mp r.2.1)
        intro w h k
        exact ne (h.symm.trans k)
      rw [Measure.real,this]; simp
    · simp
  | succ n ih => rw [avg_step r,ih,Function.iterate_succ_apply]

theorem avg_event (n : ℕ) [IsProbabilityMeasure μ] (E : Set (Conf N q)) :
    avg μ n (fun x => if x ∈ E then 1 else 0) = μ.real {w | w n ∈ E} := by
  have split : {w : Path (ZMod N) q | w n ∈ E} =
      ⋃ x ∈ Finset.univ.filter (· ∈ E), {w | w n = x} := by
    ext w; simp
  rw [split,measureReal_biUnion_finset]
  · simp [avg,Finset.sum_filter]
  · intro x _ z _ ne
    exact Set.disjoint_left.mpr fun w h k => ne (h.symm.trans k)
  · exact fun x _ => row_meas n x
end Chain

/-- With every entry positive, two starting letters are forgotten on a ring. -/
theorem forgets [NeZero N] {Q : Table q} (pos : Positive Q) {a a' : Word q}
    {μ ν : Measure (Path (ZMod N) q)} (r : Runs (ring N) Q a μ) (r' : Runs (ring N) Q a' ν)
    (E : Set (Conf N q)) {β : ℝ} (hβ : 0 < β) :
    ∃ n₀, ∀ n ≥ n₀, μ.real {w | w n ∈ E} - ν.real {w | w n ∈ E} < β := by
  have := r.1
  have := r'.1
  obtain ⟨e,he⟩ := Finite.exists_min fun z : Triple q × Word q => Q.entry z.1 z.2
  let g : ℝ := Q.entry e.1 e.2 ^ Fintype.card (ZMod N)
  have gp : 0 < g := pow_pos (pos _ _) _
  have low (x y : Conf N q) : g ≤ kernel Q x y := by
    simp only [g,kernel,← Finset.card_univ,← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => (pos _ _).le) fun i _ => he (_,_)
  have g1 : g ≤ 1 := pow_le_one₀ (pos _ _).le (Q.range _ _).2
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr g1) (by linarith : 1-g < 1)
  obtain ⟨n₀,h⟩ := Filter.eventually_atTop.mp (lim.eventually_lt_const hβ)
  refine ⟨n₀,fun n hn => ?_⟩
  rw [← avg_event,← avg_event,avg_start r,avg_start r']
  refine (squeeze_all Q gp.le low ?_ n _ _).trans_lt (h n hn)
  intro x y
  split_ifs <;> norm_num

/-- The printed sentence, with every constant left free, even an extra factor C.
It asks for nothing but the ring clause, for matrix perturbations only. -/
def PrintedRing (P : Table q) (F : Field q d) : Prop :=
  ∃ (C δ c₂ : ℝ) (N₀ : ℕ), 0 < δ ∧ 1 < c₂ ∧
  ∀ s : Word d, ∃ a : Word q, read F a = s ∧
  ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ N, N₀ ≤ N → ∀ Q : Table q, Near P Q ε →
    ∀ μ, Runs (ring N) Q a μ → ∀ (x : ZMod N) (n : ℕ), 0 < n →
      μ.real {w | read F (w n x) ≠ s} ≤ C * ε ^ h0 N c₂

def coin (q : ℕ) : Table q where
  entry _ _ := 1/Fintype.card (Word q)
  range _ _ := ⟨by positivity,(div_le_one (by exact_mod_cast Fintype.card_pos)).mpr
    (by exact_mod_cast (Fintype.card_pos (α := Word q)))⟩
  total _ := by simp

theorem coin_positive : Positive (coin q) := fun _ _ => by
  unfold coin
  have : 0 < (Fintype.card (Word q):ℝ) := by exact_mod_cast Fintype.card_pos
  positivity

theorem printed_ring_false (P : Table q) (F : Field q d) : ¬PrintedRing P F := by
  rintro ⟨C,δ,c₂,N₀,hδ,hc,spec⟩
  let N := N₀+1
  have : NeZero N := ⟨by omega⟩
  let s : Word d := fun _ => false
  let s' : Word d := fun _ => true
  have ne : s ≠ s' := fun e => Bool.false_ne_true (congrFun e ⟨0,F.nonempty⟩)
  obtain ⟨a,_,ok⟩ := spec s
  obtain ⟨a',_,ok'⟩ := spec s'
  have hp : 0 < h0 N c₂ := Real.rpow_pos_of_pos (by linarith) _
  have cont : Filter.Tendsto (fun ε : ℝ => C*ε^h0 N c₂) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have e : Filter.Tendsto (fun ε : ℝ => C*ε^h0 N c₂) (nhds 0) (nhds (C*0^h0 N c₂)) :=
      (continuous_const.mul (Real.continuous_rpow_const hp.le)).tendsto 0
    rw [Real.zero_rpow hp.ne',mul_zero] at e
    exact e.mono_left nhdsWithin_le_nhds
  obtain ⟨ε,small,e0,e1⟩ := ((cont.eventually_lt_const (show (0:ℝ) < 1/4 by norm_num)).and
    (Ioc_mem_nhdsGT (lt_min hδ one_pos))).exists
  let p : Rate := ⟨ε,e0.le,e1.trans (min_le_right _ _)⟩
  let Q := mixture P (coin q) p
  have near : Near P Q ε := mixed_near P _ p
  have pos : Positive Q := mixed_positive P _ p e0 coin_positive
  obtain ⟨μ,r⟩ := runs_exists (ring N) Q a
  obtain ⟨ν,r'⟩ := runs_exists (ring N) Q a'
  have := r.1
  have := r'.1
  let E : Set (Conf N q) := {x | read F (x 0) = s}
  obtain ⟨n₀,h⟩ := forgets pos r r' E (show (0:ℝ) < 1/2 by norm_num)
  have h := h (n₀+1) (by omega)
  have A := ok ε e0 (e1.trans (min_le_left _ _)) N (by omega) Q near μ r 0 (n₀+1) (by omega)
  have B := ok' ε e0 (e1.trans (min_le_left _ _)) N (by omega) Q near ν r' 0 (n₀+1) (by omega)
  have mE : MeasurableSet {w : Path (ZMod N) q | w (n₀+1) ∈ E} :=
    (measurable_pi_apply _) (Set.toFinite E).measurableSet
  have one : μ.real {w | w (n₀+1) ∈ E} = 1 - μ.real {w | read F (w (n₀+1) 0) ≠ s} := by
    have c := probReal_compl_eq_one_sub (μ := μ) mE
    have e : {w : Path (ZMod N) q | w (n₀+1) ∈ E}ᶜ = {w | read F (w (n₀+1) 0) ≠ s} := rfl
    rw [e] at c
    linarith
  have two : ν.real {w | w (n₀+1) ∈ E} ≤ ν.real {w | read F (w (n₀+1) 0) ≠ s'} :=
    measureReal_mono fun w (k : read F (w (n₀+1) 0) = s) => fun k' => ne (k.symm.trans k')
  linarith

end
end Gacs.Strong.Full

