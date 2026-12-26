module

public import Gacs.Paper.S07.Toss
public import Cont32.Clock

/-! Coins that settle at a random moment. In §7 a coin is one fresh letter at a known
place. A clock cell uses its coin when its clock wraps, which happens at some row with
a small chance in each row. For independent letters this is no loss: in every row the
stake is a fair price for the letter which may settle it. -/

@[expose] public section

namespace Cont32
open MeasureTheory Gacs.Paper
open Gacs.Paper.Seven hiding Toss tossed toss_chosen no_toss stake_budget
open Gacs.Strong (Word Triple Table Path line localRow)
open Wide (Noise upper)
open scoped ENNReal Classical
noncomputable section

variable {q : ℕ} {P : Noise q} {V : Region} {ι α : Type}

/-- With no noise around the table, the prices of the letters add up to one. -/
theorem outlay_total (e : P.rate = 0) (r : Triple q) : ∑ s, outlay P r {s} = 1 := by
  have o (s : Word q) : outlay P r {s} = ENNReal.ofReal (P.table.entry r s) := by
    rw [outlay,e,add_zero,min_eq_right (Gacs.Strong.mass_range _ _ _).2]
    simp [Gacs.Strong.mass]
  simp only [o]
  rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => (P.table.range r s).1,P.table.total,ENNReal.ofReal_one]

/-- A process that holds a stake which is fair in each row for one letter of the row. -/
structure Toss (P : Noise q) (V : Region) (U : Paths q → Region) (t p : ℝ≥0∞)
    (K : Process q) : Prop where
  meas : ∀ n, Measurable (K n)
  initial : ∀ w, K 0 w = t
  support : uses V K
  alloc : allocated K U
  step : ∀ n w, (∀ u, K (n+1) (replace n w u) = K n w) ∨
    (P.rate = 0 ∧ ∃ (x : ℤ) (φ : Word q → ℝ≥0∞), (x,(n:Time)+1) ∈ U w ∧ (∀ u, K (n+1) (replace n w u) = φ (u x)) ∧
      ∑ s, outlay P (localRow line w n x) {s} * φ s ≤ K n w)

variable {U : Paths q → Region} {t p : ℝ≥0∞} {K : Process q}

theorem one_letter (P : Noise q) (r : ℤ → Triple q) (x : ℤ) (φ : Word q → ℝ≥0∞) :
    upper P r (fun u : Draw q => φ (u x)) ≤ ∑ s, outlay P (r x) {s} * φ s := by
  refine Wide.upper_le fun ν a => ?_
  have m (s : Word q) : MeasurableSet {u : Draw q | u x ∈ ({s} : Set (Word q))} :=
    (MeasurableSet.of_discrete (s := ({s} : Set (Word q)))).preimage (measurable_pi_apply x)
  have e : (fun u : Draw q => φ (u x)) = fun u => ∑ s, φ s * (if u x ∈ ({s} : Set (Word q)) then 1 else 0) := by
    funext u; simp
  rw [e,lintegral_finsetSum _ fun s _ => ((Measurable.ite (m s) measurable_const measurable_const).const_mul _)]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [lintegral_const_mul _ (Measurable.ite (m s) measurable_const measurable_const),mul_comm]
  exact mul_le_mul' ((Wide.le_upper a _).trans (by convert letter_mean P r x {s})) le_rfl

/-- In particular it is an ordinary budget. -/
theorem Toss.budget (h : Toss P V U t p K) (_ : p ≤ t) : Budget P V t K := by
  refine ⟨h.meas,h.initial,h.support,fun n w => ?_⟩
  rcases h.step n w with c | ⟨_,x,φ,_,k,l⟩
  · simp only [c,Wide.upper_const,le_refl]
  · simp only [k]
    exact (one_letter P _ x φ).trans l

theorem Toss.before {R : Region} (h : Toss P V (fun _ => R) t p K) {s : Time}
    (later : ∀ z ∈ R, s < z.2) (n : ℕ) (hn : (n:Time) ≤ s) (w : Paths q) : K n w = t := by
  induction n with
  | zero => exact h.initial w
  | succ n ih =>
    have e : K (n+1) w = K (n+1) (replace n w (w (n+1))) := by
      refine h.support n _ _ (fun j l => (old w _ l).symm) fun x _ => ?_
      rw [new]
    rcases h.step n w with c | ⟨_,x,φ,mem,_⟩
    · rw [e,c]
      exact ih ((Nat.cast_le.mpr (Nat.le_succ _)).trans hn)
    · have l := later _ mem
      exact absurd (by simpa using hn) l.not_ge

/-- Choosing which coin to look at, from the past only, gives a coin again. -/
theorem Toss.select {J : Interval} (S : Selector (filtration q) J α)
    {F : Condition α → Process q} {R : Condition α → Region}
    (h : ∀ c, Toss P (region c.2) (fun _ => R c) t p (F c)) (sub : ∀ c, R c ⊆ region c.2)
    (fits : ∀ w, region (S.choose w).2 ⊆ V) :
    Toss P V (fun w => R (S.choose w)) t p (activated S t F) := by
  refine ⟨?_,activated_zero S t F,?_,?_,?_⟩
  · rintro (_ | n)
    · simpa only [funext (activated_zero S t F)] using
        (measurable_const : Measurable (fun _ : Paths q => t))
    · exact Measurable.ite (ready_past S n).1
        (selected_meas S (fun c => F c (n+1)) (fun c => (h c).meas _)) measurable_const
  · intro n w v e k
    simp only [activated,← ready_same S n e]
    split
    · rename_i r
      rw [choice_same S n e r]
      exact (h _).support n _ _ e fun x hx => k x (fits w hx)
    · rfl
  · intro n w u v e
    simp only [onRow,active_row]
    split
    · exact (h (S.choose w)).alloc n w u v e
    · rfl
  · intro n w
    have mono : ready S n w → ready S (n+1) w := fun a =>
      lt_of_lt_of_le a (Nat.cast_le.mpr (Nat.le_succ _))
    by_cases r : ready S (n+1) w
    · have now : activated S t F n w = F (S.choose w) n w := by
        rw [activated]
        split
        · rfl
        · rename_i no
          exact ((h (S.choose w)).before (fun z hz => strictly_after S w z (sub _ hz)) n
            (le_of_not_gt no) w).symm
      simp only [active_row,ite_eq_left r,now]
      exact (h (S.choose w)).step n w
    · refine Or.inl fun u => ?_
      rw [active_row,ite_eq_right r,activated,ite_eq_right (mt mono r)]

variable {I : Finset ι} {C : ι → Process q} {R : ι → Paths q → Region}

/-- Several letters of one row, all at different sites. -/
theorem few_letters (e : P.rate = 0) (r : ℤ → Triple q) (J : Finset ι) (x : ι → ℤ)
    (inj : ∀ i ∈ J, ∀ j ∈ J, x i = x j → i = j) (φ : ι → Word q → ℝ≥0∞) (k : ι → ℝ≥0∞)
    (fair : ∀ i ∈ J, ∑ s, outlay P (r (x i)) {s} * φ i s ≤ k i) {d : ℝ≥0∞} (ld : d ≤ 1) :
    upper P r (fun u : Draw q => 1 - d * ∏ i ∈ J, (1 - φ i (u (x i)))) ≤ 1 - d * ∏ i ∈ J, (1 - k i) := by
  refine Wide.upper_le fun ν a => ?_
  let m (i : ι) (s : Word q) : ℝ≥0∞ := outlay P (r (x i)) {s}
  have total (i : ι) : ∑ s, m i s = 1 := outlay_total e _
  let G (y : J → Word q) : ℝ≥0∞ := 1 - d * ∏ i : J, (1 - φ i (y i))
  let look (u : Draw q) : J → Word q := fun i => u (x i)
  have lm : Measurable look := measurable_pi_iff.mpr fun i => measurable_pi_apply _
  have e1 : (fun u : Draw q => 1 - d * ∏ i ∈ J, (1 - φ i (u (x i)))) = fun u => G (look u) := by
    funext u
    simp only [G,look]
    rw [← Finset.prod_coe_sort J fun i => 1 - φ i (u (x i))]
  have cell (y : J → Word q) : ν.map look {y} ≤ ∏ i : J, m i (y i) := by
    rw [Measure.map_apply lm (measurableSet_singleton y)]
    let A : ℤ → Finset (Word q) := fun z => if h : ∃ i : J, x i = z then {y h.choose} else ∅
    have at' (i : J) : A (x i) = {y i} := by
      have h : ∃ j : J, x j = x i := ⟨i,rfl⟩
      have c : h.choose = i := Subtype.ext (inj _ h.choose.2 _ i.2 h.choose_spec)
      simp only [A,dite_eq_left h,c]
    have eq : look ⁻¹' {y} = Wide.tile (J.image x) A := by
      ext u
      simp only [Set.mem_preimage,Set.mem_singleton_iff,Wide.tile,Set.mem_ofPred_eq,Finset.mem_image]
      constructor
      · rintro h z ⟨i,hi,rfl⟩
        rw [at' ⟨i,hi⟩,Finset.mem_singleton]
        exact congrFun h ⟨i,hi⟩
      · intro h
        funext i
        have k := h (x i) ⟨i,i.2,rfl⟩
        rw [at' i,Finset.mem_singleton] at k
        exact k
    rw [eq]
    refine (a _ _).trans (le_of_eq ?_)
    rw [Finset.prod_image inj,← Finset.prod_coe_sort J]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Wide.fee,at' i,m,outlay]
    congr 4
    simp
  rw [e1,← lintegral_map (f := G) (measurable_of_finite G) lm,lintegral_fintype]
  have low : d * ∏ i ∈ J, (1 - k i) ≤ ∑ y : J → Word q, (∏ i : J, m i (y i)) * (d * ∏ i : J, (1 - φ i (y i))) := by
    have s : ∑ y : J → Word q, (∏ i : J, m i (y i)) * (d * ∏ i : J, (1 - φ i (y i))) =
        d * ∏ i : J, ∑ s, m i s * (1 - φ i s) := by
      rw [Finset.prod_univ_sum,Fintype.piFinset_univ,Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.prod_mul_distrib]; ring
    rw [s,← Finset.prod_coe_sort J]
    refine mul_le_mul' le_rfl (Finset.prod_le_prod fun i _ => ?_)
    refine (tsub_le_tsub_left (fair i i.2) 1).trans ?_
    rw [tsub_le_iff_right,← Finset.sum_add_distrib]
    refine (total i).ge.trans (Finset.sum_le_sum fun s _ => ?_)
    have o : (1:ℝ≥0∞) ≤ (1 - φ i s) + φ i s := le_tsub_add
    calc m i s = m i s * 1 := (mul_one _).symm
      _ ≤ m i s * ((1 - φ i s) + φ i s) := mul_le_mul' le_rfl o
      _ = _ := mul_add _ _ _
  have all : ∑ y : J → Word q, ∏ i : J, m i (y i) = 1 := by
    have := (Finset.prod_univ_sum (fun _ : J => (Finset.univ : Finset (Word q))) fun i s => m i s)
    rw [Fintype.piFinset_univ] at this
    rw [← this]
    simp [total]
  have small (y : J → Word q) : d * ∏ i : J, (1 - φ i (y i)) ≤ 1 :=
    mul_le_one' ld (Finset.prod_le_one fun _ _ => tsub_le_self)
  have fin : d * ∏ i ∈ J, (1 - k i) ≠ ∞ :=
    ((mul_le_one' ld (Finset.prod_le_one fun _ _ => tsub_le_self)).trans_lt ENNReal.one_lt_top).ne
  refine ENNReal.le_sub_of_add_le_right fin ?_
  calc ∑ y, G y * ν.map look {y} + d * ∏ i ∈ J, (1 - k i)
      ≤ ∑ y, G y * (∏ i : J, m i (y i)) + ∑ y : J → Word q, (∏ i : J, m i (y i)) * (d * ∏ i : J, (1 - φ i (y i))) :=
        add_le_add (Finset.sum_le_sum fun y _ => mul_le_mul' le_rfl (cell y)) low
    _ = ∑ y : J → Word q, ∏ i : J, m i (y i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [mul_comm (G y),← mul_add,tsub_add_cancel_of_le (small y),mul_one]
    _ = 1 := all

/-- The four-coin step. No numerical test is needed here: the letters are independent. -/
theorem stake_budget (h : ∀ i ∈ I, Toss P V (R i) t p (C i))
    (sep : ∀ w, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (R i w) (R j w))
    (_ : ∀ k ≤ I.card, ((2^k-1 : ℕ) : ℝ≥0∞) * p^k ≤ 1 - (1-t)^k) {a : ℝ≥0∞} (la : a ≤ 1) :
    Budget P V (1 - a * (1-t)^I.card) (stake a I C) := by
  have mr (n) : Measurable (rest I C n) :=
    Finset.measurable_prod _ fun i hi => measurable_const.sub ((h i hi).meas n)
  refine ⟨fun n => measurable_const.sub (measurable_const.mul (mr n)),fun w => ?_,?_,fun n w => ?_⟩
  · unfold stake rest
    rw [Finset.prod_congr rfl fun i hi => by rw [(h i hi).initial w],Finset.prod_const]
  · intro n w v e k
    unfold stake rest
    rw [Finset.prod_congr rfl fun i hi => by rw [(h i hi).support n w v e k]]
  let still (i : ι) := ∀ u, C i (n+1) (replace n w u) = C i n w
  let J := I.filter fun i => ¬still i
  have draw (i) (hi : i ∈ J) := ((h i (Finset.mem_filter.mp hi).1).step n w).resolve_left (Finset.mem_filter.mp hi).2
  let c := ∏ i ∈ I.filter still, (1 - C i n w)
  have lc : c ≤ 1 := Finset.prod_le_one fun _ _ => tsub_le_self
  have now : rest I C n w = c * ∏ i ∈ J, (1 - C i n w) := by
    unfold rest
    exact (Finset.prod_filter_mul_prod_filter_not I still _).symm
  rcases J.eq_empty_or_nonempty with z | ⟨i₀,h₀⟩
  · have s (u : Draw q) : stake a I C (n+1) (replace n w u) = stake a I C n w := by
      unfold stake rest
      rw [Finset.prod_congr rfl fun i hi => ?_]
      by_contra no
      have : i ∈ J := Finset.mem_filter.mpr ⟨hi,fun q => no (by rw [q u])⟩
      simp [z] at this
    simp only [s,Wide.upper_const,le_refl]
  have e : P.rate = 0 := (draw i₀ h₀).1
  choose! x φ mem next fair using fun i hi => (draw i hi).2
  have after' (u : Draw q) : stake a I C (n+1) (replace n w u) = 1 - a*c * ∏ i ∈ J, (1 - φ i (u (x i))) := by
    unfold stake rest
    rw [← Finset.prod_filter_mul_prod_filter_not I still,
      Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2 u],mul_assoc]
    congr 3
    exact Finset.prod_congr rfl fun i hi => by rw [next i hi]
  have inj : ∀ i ∈ J, ∀ j ∈ J, x i = x j → i = j := by
    intro i hi j hj e
    by_contra ne
    have l := mem j hj
    rw [← e] at l
    exact Set.disjoint_left.mp (sep w i (Finset.mem_filter.mp hi).1 j
      (Finset.mem_filter.mp hj).1 ne) (mem i hi) l
  simp only [after']
  refine (few_letters e _ J x inj φ (fun i => C i n w) fair (mul_le_one' la lc)).trans (le_of_eq ?_)
  unfold stake
  rw [now,mul_assoc]

theorem Toss.mono {V' : Region} {U' : Paths q → Region} (h : Toss P V U t p K) (a : V ⊆ V')
    (b : ∀ w, U w ⊆ U' w) : Toss P V' U' t p K := by
  refine ⟨h.meas,h.initial,fun n w v e k => h.support n w v e fun x l => k x (a l),
    fun n w c d e => h.alloc n w c d fun x l => e x (b w l),fun n w => ?_⟩
  rcases h.step n w with c | ⟨e,x,S,m,r⟩
  · exact Or.inl c
  · exact Or.inr ⟨e,x,S,b w m,r⟩

/-- A larger stake pays as well. -/
theorem Toss.raise (h : Toss P V U t p K) (e : P.rate = 0) (c p' : ℝ≥0∞) :
    Toss P V U (t+c) p' (fun n w => K n w + c) := by
  refine ⟨fun n => (h.meas n).add measurable_const,fun w => by rw [h.initial],
    fun n w v a k => by simp only [h.support n w v a k],
    fun n w u v k => congrArg (· + c) (h.alloc n w u v k),fun n w => ?_⟩
  rcases h.step n w with k | ⟨_,x,φ,m,k,l⟩
  · exact Or.inl fun u => by simp only [k u]
  · refine Or.inr ⟨e,x,fun s => φ s + c,m,fun u => by simp only [k u],?_⟩
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,outlay_total e,one_mul]
    exact add_le_add l le_rfl

/-- The event is decided against us by letters in the region. -/
def tossed (P : Noise q) (V : Region) (t p : ℝ≥0∞) (E : Set (Paths q)) :=
  ∃ K, Toss P V (fun _ => V) t p K ∧ pays K E

theorem no_toss (V : Region) : tossed P V t p ∅ :=
  ⟨fun _ _ => t,⟨fun _ => measurable_const,fun _ => rfl,fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ => rfl,fun _ _ => Or.inl fun _ => rfl⟩,0,fun _ _ _ h => h.elim⟩

theorem tossed.widen {V' : Region} {E E' : Set (Paths q)} (h : tossed P V t p E) (a : V ⊆ V')
    (e : E' ⊆ E) : tossed P V' t p E' := by
  obtain ⟨K,k,N,z⟩ := h
  exact ⟨K,k.mono a fun _ => a,N,fun n l w m => z n l w (e m)⟩

theorem tossed.raise {E : Set (Paths q)} (h : tossed P V t p E) (e : P.rate = 0) {t' : ℝ≥0∞} (l : t ≤ t') (p' : ℝ≥0∞) :
    tossed P V t' p' E := by
  obtain ⟨K,k,N,z⟩ := h
  refine ⟨_,by simpa only [add_tsub_cancel_of_le l] using k.raise e (t'-t) p',N,fun n hn w hw => (z n hn w hw).trans le_self_add⟩

theorem tossed.covers {E : Set (Paths q)} (h : tossed P V t p E) : covers P V E t := by
  obtain ⟨K,k,z⟩ := h
  have k' : Toss P V (fun _ => V) t 0 K := ⟨k.meas,k.initial,k.support,k.alloc,k.step⟩
  exact ⟨K,k'.budget zero_le,z⟩

theorem toss_chosen {J : Interval} (S : Selector (filtration q) J α)
    {R : Condition α → Region} {E : Condition α → Set (Paths q)}
    (h : ∀ c, tossed P (R c) t p (E c)) (sub : ∀ c, R c ⊆ region c.2)
    (fits : ∀ w, region (S.choose w).2 ⊆ V) :
    ∃ K, Toss P V (fun w => R (S.choose w)) t p K ∧ pays K {w | w ∈ E (S.choose w)} := by
  choose F a d using h
  refine ⟨_,Toss.select S (fun c => (a c).mono (sub c) fun _ => Set.Subset.rfl) sub fits,?_⟩
  unfold pays at d
  choose T good using d
  obtain ⟨M,up⟩ := (S.finite.image T).bddAbove
  refine ⟨max M (⌊J.hi⌋₊+1),?_⟩
  intro v hv w y
  have z := max_le_iff.mp hv
  have r : ready S v w := (S.lies w).2.trans_lt (Nat.lt_of_floor_lt z.2)
  rw [activated,ite_eq_left r]
  exact good _ v ((up ⟨_,⟨w,rfl⟩,rfl⟩).trans z.1) w y

end
end Cont32
#print axioms Cont32.stake_budget
#print axioms Cont32.toss_chosen
