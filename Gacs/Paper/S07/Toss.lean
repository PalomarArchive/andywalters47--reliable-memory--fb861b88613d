module

public import Gacs.Paper.S07.Insurance
public import Gacs.Paper.S07.FirstBudget

/-! The four-coin step under wide noise. Upper bounds on single bad coins do
not limit the chance that some coin is bad by less than their sum. Bounds on
every joint pattern do. So a coin is not an arbitrary budget here: it must
come from one fresh letter, whose place may be chosen while the run unfolds,
and both of its outcomes must be priced. -/

@[expose] public section

namespace Gacs.Paper.Seven

open MeasureTheory
open Gacs.Strong (Word Triple Table Path Past Runs line localRow)
open Wide (Noise upper Obeys)
open scoped ENNReal Classical
noncomputable section

variable {q : ℕ} {P : Noise q} {V : Region} {ι α : Type}

/-- For distinct sites, the chance that at least one letter is bad is at most
the number of patterns with a bad letter times the price of one pattern. -/
theorem some_bad {r : ℤ → Triple q} {ν : Measure (Draw q)} (a : Wide.allowed P r ν)
    (J : Finset ι) (x : ι → ℤ) (S : ι → Set (Word q)) {p : ℝ≥0∞}
    (inj : ∀ i ∈ J, ∀ j ∈ J, x i = x j → i = j)
    (bad : ∀ i ∈ J, outlay P (r (x i)) (S i) ≤ p)
    (good : ∀ i ∈ J, outlay P (r (x i)) (S i)ᶜ ≤ p) :
    ν {u | ∃ i ∈ J, u (x i) ∈ S i} ≤ (2^J.card-1 : ℕ) * p^J.card := by
  let D (T : Finset ι) (i : ι) : Set (Word q) := if i ∈ T then S i else (S i)ᶜ
  let E (T : Finset ι) : Set (Draw q) := {u | ∀ i ∈ J, u (x i) ∈ D T i}
  have cost (T : Finset ι) : ν (E T) ≤ p^J.card := by
    let A : ℤ → Finset (Word q) := fun y =>
      if h : ∃ i ∈ J, x i = y then (D T h.choose).toFinset else ∅
    have at' (i) (hi : i ∈ J) : A (x i) = (D T i).toFinset := by
      have h : ∃ j ∈ J, x j = x i := ⟨i,hi,rfl⟩
      have e : h.choose = i := inj _ h.choose_spec.1 _ hi h.choose_spec.2
      simp only [A,dite_eq_left h,e]
    have eq : E T = Wide.tile (J.image x) A := by
      ext u
      simp only [E,Wide.tile,Set.mem_ofPred_eq,Finset.mem_image]
      constructor
      · rintro h y ⟨i,hi,rfl⟩
        rw [at' i hi]
        exact Set.mem_toFinset.mpr (h i hi)
      · intro h i hi
        have k := h (x i) ⟨i,hi,rfl⟩
        rw [at' i hi] at k
        exact Set.mem_toFinset.mp k
    rw [eq]
    refine (a _ _).trans ?_
    rw [Finset.prod_image inj,← Finset.prod_const]
    refine Finset.prod_le_prod fun i hi => ?_
    unfold Wide.fee
    rw [at' i hi]
    change outlay P (r (x i)) (D T i) ≤ p
    by_cases t : i ∈ T
    · simpa only [D,ite_eq_left t] using bad i hi
    · simpa only [D,ite_eq_right t] using good i hi
  have cover : {u : Draw q | ∃ i ∈ J, u (x i) ∈ S i} ⊆ ⋃ T ∈ J.powerset.erase ∅, E T := by
    rintro u ⟨i,hi,hu⟩
    refine Set.mem_iUnion₂.mpr ⟨J.filter fun i => u (x i) ∈ S i,?_,fun j hj => ?_⟩
    · refine Finset.mem_erase.mpr ⟨?_,Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
      exact Finset.ne_empty_of_mem (Finset.mem_filter.mpr ⟨hi,hu⟩)
    · by_cases t : u (x j) ∈ S j
      · simp [D,hj,t]
      · simp [D,hj,t]
  refine (measure_mono cover).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ _ fun T _ => cost T).trans_eq ?_
  rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset J),Finset.card_powerset,nsmul_eq_mul]

/-- A process that holds the stake t until a single fresh letter, at a place
known beforehand, settles it to one (bad) or zero (good). -/
structure Toss (P : Noise q) (V : Region) (U : Paths q → Region) (t p : ℝ≥0∞)
    (K : Process q) : Prop where
  meas : ∀ n, Measurable (K n)
  initial : ∀ w, K 0 w = t
  support : uses V K
  alloc : allocated K U
  step : ∀ n w, (∀ u, K (n+1) (replace n w u) = K n w) ∨
    (K n w = t ∧ ∃ x S, (x,(n:Time)+1) ∈ U w ∧
      outlay P (localRow line w n x) S ≤ p ∧ outlay P (localRow line w n x) Sᶜ ≤ p ∧
      ∀ u, K (n+1) (replace n w u) = if u x ∈ S then 1 else 0)

variable {U : Paths q → Region} {t p : ℝ≥0∞} {K : Process q}

/-- In particular it is an ordinary budget. -/
theorem Toss.budget (h : Toss P V U t p K) (l : p ≤ t) : Budget P V t K := by
  refine ⟨h.meas,h.initial,h.support,fun n w => ?_⟩
  rcases h.step n w with c | ⟨e,x,S,_,b,_,k⟩
  · simp only [c,Wide.upper_const,le_refl]
  · simp only [k,e]
    exact (letter_mean P _ x S).trans (b.trans l)

/-- No settlement happens before the region of its letter begins. -/
theorem Toss.before {R : Region} (h : Toss P V (fun _ => R) t p K) {s : Time}
    (later : ∀ z ∈ R, s < z.2) (n : ℕ) (hn : (n:Time) ≤ s) (w : Paths q) : K n w = t := by
  induction n with
  | zero => exact h.initial w
  | succ n ih =>
    have e : K (n+1) w = K (n+1) (replace n w (w (n+1))) := by
      refine h.support n _ _ (fun j l => (old w _ l).symm) fun x _ => ?_
      rw [new]
    rcases h.step n w with c | ⟨_,x,S,mem,_⟩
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

def rest (I : Finset ι) (C : ι → Process q) : Process q := fun n w => ∏ i ∈ I, (1 - C i n w)

def stake (a : ℝ≥0∞) (I : Finset ι) (C : ι → Process q) : Process q := fun n w => 1 - a * rest I C n w

theorem rest_le_one (I : Finset ι) (C : ι → Process q) (n : ℕ) (w : Paths q) : rest I C n w ≤ 1 :=
  Finset.prod_le_one fun _ _ => tsub_le_self

/-- The step itself. Coins may settle in the same row or in different rows,
at places that depend on the past, and the noise may coordinate them. The
numbers only have to pass one test for each count k of coins in a row. -/
theorem stake_budget (h : ∀ i ∈ I, Toss P V (R i) t p (C i))
    (sep : ∀ w, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (R i w) (R j w))
    (num : ∀ k ≤ I.card, ((2^k-1 : ℕ) : ℝ≥0∞) * p^k ≤ 1 - (1-t)^k) {a : ℝ≥0∞} (la : a ≤ 1) :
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
  have draw (i) (hi : i ∈ J) : C i n w = t ∧ ∃ x S, (x,(n:Time)+1) ∈ R i w ∧
      outlay P (localRow line w n x) S ≤ p ∧ outlay P (localRow line w n x) Sᶜ ≤ p ∧
      ∀ u, C i (n+1) (replace n w u) = if u x ∈ S then 1 else 0 :=
    ((h i (Finset.mem_filter.mp hi).1).step n w).resolve_left (Finset.mem_filter.mp hi).2
  choose! held x S mem bad good next using draw
  let c := ∏ i ∈ I.filter still, (1 - C i n w)
  have lc : c ≤ 1 := Finset.prod_le_one fun _ _ => tsub_le_self
  let B : Set (Draw q) := {u | ∃ i ∈ J, u (x i) ∈ S i}
  have now : rest I C n w = c * (1-t)^J.card := by
    unfold rest
    rw [← Finset.prod_filter_mul_prod_filter_not I still]
    congr 1
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi => by rw [held i hi]
  have after' (u : Draw q) : rest I C (n+1) (replace n w u) = if u ∈ B then 0 else c := by
    unfold rest
    rw [← Finset.prod_filter_mul_prod_filter_not I still,
      Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2 u]]
    split
    · rename_i hu
      obtain ⟨i,hi,hs⟩ := hu
      have z : ∏ i ∈ I.filter (fun i => ¬still i), (1 - C i (n+1) (replace n w u)) = 0 :=
        Finset.prod_eq_zero hi (by rw [next i hi,ite_eq_left hs,tsub_self])
      rw [z,mul_zero]
    · rename_i hu
      have o : ∏ i ∈ I.filter (fun i => ¬still i), (1 - C i (n+1) (replace n w u)) = 1 :=
        Finset.prod_eq_one fun i hi => by
          rw [next i hi,ite_eq_right fun s => hu ⟨i,hi,s⟩,tsub_zero]
      rw [o,mul_one]
  have inj : ∀ i ∈ J, ∀ j ∈ J, x i = x j → i = j := by
    intro i hi j hj e
    by_contra ne
    have l := mem j hj
    rw [← e] at l
    exact Set.disjoint_left.mp (sep w i (Finset.mem_filter.mp hi).1 j
      (Finset.mem_filter.mp hj).1 ne) (mem i hi) l
  have mB : MeasurableSet B := by
    have e : B = ⋃ i ∈ J, {u : Draw q | u (x i) ∈ S i} := by ext u; simp [B]
    rw [e]
    exact MeasurableSet.biUnion J.countable_toSet fun i _ =>
      (MeasurableSet.of_discrete (s := S i)).preimage (measurable_pi_apply (x i))
  let d := a * c
  have ld : d ≤ 1 := mul_le_one' la lc
  refine Wide.upper_le fun ν al => ?_
  have pt (u : Draw q) : stake a I C (n+1) (replace n w u) ≤ (1-d) + B.indicator (fun _ => d) u := by
    unfold stake
    rw [after']
    by_cases hu : u ∈ B
    · simp only [ite_eq_left hu,mul_zero,tsub_zero,Set.indicator_of_mem hu]
      exact (tsub_add_cancel_of_le ld).ge
    · simp only [ite_eq_right hu,Set.indicator_of_notMem hu,add_zero,d,le_refl]
  have sz : J.card ≤ I.card := Finset.card_filter_le _ _
  calc ∫⁻ u, stake a I C (n+1) (replace n w u) ∂ν
      ≤ ∫⁻ u, (1-d) + B.indicator (fun _ => d) u ∂ν := lintegral_mono pt
    _ = (1-d) * ν Set.univ + d * ν B := by
      rw [lintegral_add_left measurable_const,lintegral_const,lintegral_indicator_const mB]
    _ ≤ (1-d) + d * (1 - (1-t)^J.card) := add_le_add (mul_le_of_le_one_right' al.total)
      (mul_le_mul' le_rfl ((some_bad al J x S inj bad good).trans (num _ sz)))
    _ = 1 - d * (1-t)^J.card := by
      have g : d * (1-t)^J.card ≤ d :=
        mul_le_of_le_one_right' (pow_le_one₀ zero_le tsub_le_self)
      rw [ENNReal.mul_sub fun _ _ => (ld.trans_lt ENNReal.one_lt_top).ne,mul_one,
        tsub_add_tsub_cancel ld g]
    _ = stake a I C n w := by
      unfold stake
      rw [now,← mul_assoc]

/-- The present stake 9/16 passes the test for up to four coins with bias at
most 1/4096, the bound that `Lift21.small_extra` already uses. -/
theorem four_test : ∀ k ≤ 4, ((2^k-1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (1/2+1/4096))^k ≤
    1 - (1 - ENNReal.ofReal (9/16))^k := by
  intro k hk
  have e : (1 - ENNReal.ofReal (9/16) : ℝ≥0∞) = ENNReal.ofReal (7/16) := by
    rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub _ (by norm_num)]
    norm_num
  rw [e,← ENNReal.ofReal_pow (by norm_num),← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_one,← ENNReal.ofReal_sub _ (by positivity),
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  interval_cases k <;> norm_num

/-- One growth attempt under wide noise costs the same as it does today. -/
theorem four_coins {C : Fin 4 → Process q} {R : Fin 4 → Paths q → Region}
    (h : ∀ i, Toss P V (R i) (ENNReal.ofReal (9/16)) (ENNReal.ofReal (1/2+1/4096)) (C i))
    (sep : ∀ w i j, i ≠ j → Disjoint (R i w) (R j w)) :
    Budget P V (1 - ENNReal.ofReal (1/2) * (1 - ENNReal.ofReal (9/16))^4)
      (stake (ENNReal.ofReal (1/2)) Finset.univ C) := by
  have k := stake_budget (I := Finset.univ) (fun i _ => h i) (fun w i _ j _ => sep w i j)
    (by simpa using four_test) (a := ENNReal.ofReal (1/2))
    (ENNReal.ofReal_le_one.mpr (by norm_num))
  simpa using k

theorem Toss.mono {V' : Region} {U' : Paths q → Region} (h : Toss P V U t p K) (a : V ⊆ V')
    (b : ∀ w, U w ⊆ U' w) : Toss P V' U' t p K := by
  refine ⟨h.meas,h.initial,fun n w v e k => h.support n w v e fun x l => k x (a l),
    fun n w c d e => h.alloc n w c d fun x l => e x (b w l),fun n w => ?_⟩
  rcases h.step n w with c | ⟨e,x,S,m,r⟩
  · exact Or.inl c
  · exact Or.inr ⟨e,x,S,b w m,r⟩

/-- The event is decided against us by one fresh letter in the region. -/
def tossed (P : Noise q) (V : Region) (t p : ℝ≥0∞) (E : Set (Paths q)) :=
  ∃ K, Toss P V (fun _ => V) t p K ∧ pays K E

theorem no_toss (V : Region) : tossed P V t p ∅ :=
  ⟨fun _ _ => t,⟨fun _ => measurable_const,fun _ => rfl,fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ => rfl,fun _ _ => Or.inl fun _ => rfl⟩,0,fun _ _ _ h => h.elim⟩

theorem tossed.widen {V' : Region} {E E' : Set (Paths q)} (h : tossed P V t p E) (a : V ⊆ V')
    (e : E' ⊆ E) : tossed P V' t p E' := by
  obtain ⟨K,k,N,z⟩ := h
  exact ⟨K,k.mono a fun _ => a,N,fun n l w m => z n l w (e m)⟩

/-- One for a letter in the bad set and zero for any other. -/
def score (S : SubsetMap q) (a : Word q) (r : Triple q) : ℝ≥0∞ := if a ∈ S r then 1 else 0

/-- The letter written at x by update n+1. -/
def onLetter (t : ℝ≥0∞) (S : SubsetMap q) (n : ℕ) (x : ℤ) : Process q := fun m w =>
  if m ≤ n then t else score S (w (n+1) x) (localRow line w n x)

theorem one_toss {n : ℕ} {x : ℤ} {S : SubsetMap q} (mem : (x,(n:Time)+1) ∈ V)
    (bad : ∀ r, outlay P r (S r) ≤ p) (good : ∀ r, outlay P r (S r)ᶜ ≤ p) :
    tossed P V t p {w | w (n+1) x ∈ S (localRow line w n x)} := by
  have late (m) (l : n < m) (w : Paths q) (u : Draw q) :
      onLetter t S n x (m+1) (replace m w u) = onLetter t S n x m w := by
    simp only [onLetter,localRow,old w u (show n+1 ≤ m from l),old w u l.le,
      ite_eq_right (show ¬m+1 ≤ n by omega),ite_eq_right (show ¬m ≤ n by omega)]
  refine ⟨onLetter t S n x,⟨fun m => ?_,fun w => ite_eq_left (Nat.zero_le _),?_,?_,?_⟩,
    n+1,fun m l w h => ?_⟩
  · by_cases l : m ≤ n
    · have e : onLetter t S n x m = fun _ => t := funext fun _ => ite_eq_left l
      rw [e]
      exact measurable_const
    · have e : onLetter t S n x m = fun w => score S (w (n+1) x) (localRow line w n x) :=
        funext fun _ => ite_eq_right l
      rw [e]
      exact Measurable.ite (enters_meas ⟨x,x+1,0,0⟩ S n) measurable_const measurable_const
  · intro m w v e k
    by_cases l : m+1 ≤ n
    · simp only [onLetter,ite_eq_left l]
    · have a : w (n+1) x = v (n+1) x := by
        rcases Nat.lt_or_ge n m with c | c
        · rw [e (n+1) c]
        · obtain rfl : m = n := by omega
          exact k x mem
      simp only [onLetter,ite_eq_right l,localRow,e n (by omega),a]
  · intro m w a b e
    simp only [onRow]
    rcases Nat.lt_trichotomy m n with c | rfl | c
    · simp only [onLetter,ite_eq_left (show m+1 ≤ n from c)]
    · simp only [onLetter,localRow,new,old w _ le_rfl,e x mem]
    · rw [late m c,late m c]
  · intro m w
    rcases Nat.lt_trichotomy m n with c | rfl | c
    · exact Or.inl fun u => by
        simp only [onLetter,ite_eq_left (show m+1 ≤ n from c),ite_eq_left c.le]
    · refine Or.inr ⟨ite_eq_left le_rfl,x,S (localRow line w m x),mem,bad _,good _,fun u => ?_⟩
      simp only [onLetter,ite_eq_right (show ¬m+1 ≤ m by omega),localRow,new,old w u le_rfl]
      rfl
    · exact Or.inl (late m c w)
  · simp only [onLetter,ite_eq_right (show ¬m ≤ n by omega)]
    exact (ite_eq_left (show w (n+1) x ∈ S (localRow line w n x) from h)).ge

/-- The coin looked at may be chosen from the past. -/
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
end Gacs.Paper.Seven
