module

public import Gacs.Paper.Frontier.TintRuns
public import Gacs.Paper.Gap15.EarlierSlice

/-! §16.3. Price the absences of one color, move the observation to any earlier date and stop its grant line there. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus.Tint
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15 Frontier.Cradle.Splice
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m n q : ℕ} {j k c : Bool}

def misses (A : Scene s S D) (c : Bool) (o y : ℤ) (a b : Time) : Set ℝ :=
  {w | w ∈ Set.Ioc (a:ℝ) (b:ℝ) ∧ ¬tinted A c o y w.toNNReal}

def before (p : Gap15.Fields A) (c : Bool) (r : Rim) (o : ℤ) (a b : Time) (q : ℕ) :
    Set ℝ := {z | z ∈ misses A c o (r.place 0) (beginRim s a) b ∧
      ¬gone p c r o a b z.toNNReal q}

def after (p : Gap15.Fields A) (c : Bool) (r : Rim) (o : ℤ) (a b : Time) (q : ℕ) (z : ℝ) :=
  ∃ u, beginRim s a ≤ u ∧ gone p c r o a b u q ∧ u+markTime s (q+1) ≤ z.toNNReal

theorem missed {z : ℝ} (h : z ∈ misses A c o y a b) :
    0 ≤ z ∧ a < z.toNNReal ∧ z.toNNReal ≤ b := by
  have x : 0 ≤ z := a.coe_nonneg.trans h.1.1.le
  refine ⟨x,?_,?_⟩
  · rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ x]
    exact h.1.1
  rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ x]
  exact h.1.2

theorem firstPortion (p : Gap15.Fields A) (c : Bool) (r : Rim) (o : ℤ) (a b : Time) (q : ℕ) :
    volume {z | z ∈ before p c r o a b (q+1) ∧
        gone p c r o a b z.toNNReal q ∧ ¬after p c r o a b q z} ≤
      ENNReal.ofReal (markTime s (q+1)) := by
  apply priceDiameter
  rintro w ⟨⟨dw,_⟩,g,_⟩ z ⟨⟨dz,_⟩,_,early⟩
  obtain ⟨p₀,k,_⟩ := missed dw
  by_contra! h
  apply early
  refine ⟨w.toNNReal,k.le,g,?_⟩
  rw [←NNReal.coe_le_coe,NNReal.coe_add,Real.coe_toNNReal _ p₀]
  exact h.le.trans (Real.le_coe_toNNReal z)

namespace Tests
variable (w : Tests A c o y j a b)
    (d : Protocol p) (law : p.writes) (clk : ClearClock p Boundary.clearDelay)
    (orders : germOrders A)
include w d law clk orders

theorem lastPortion (limit : q ≤ 75) :
    volume {z | z ∈ before p c (ray s y j) o a b (q+1) ∧
        after p c (ray s y j) o a b q z} ≤ ENNReal.ofReal (killTime s q) := by
  apply priceDiameter
  rintro x ⟨⟨k,_⟩,u,warm,past,paid⟩ z ⟨⟨_,no⟩,_⟩
  by_contra! h
  apply no
  have zz : x.toNNReal+killTime s q ≤ z.toNNReal := by
    rw [← NNReal.coe_le_coe,NNReal.coe_add,Real.coe_toNNReal _ (missed k).1]
    exact h.le.trans (Real.le_coe_toNNReal z)
  rw [ray_zero] at k
  exact (w.extinct d law clk orders past limit warm paid k.2).restrict zz le_rfl

theorem price (limit : q ≤ 76) :
    volume (before p c (ray s y j) o a b q) ≤
      ENNReal.ofReal ((familyPrice q:ℝ)*s.high) := by
  induction q with
  | zero =>
    have e : before p c (ray s y j) o a b 0 = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      exact fun t h => h.2 (fun _ k => (Nat.not_lt_zero _ k).elim)
    rw [e,measure_empty]
    exact bot_le
  | succ n ih =>
    let r := ray s y j
    let base := before p c r o a b n
    let all := before p c r o a b (n+1)
    let M := {z | z ∈ all ∧ gone p c r o a b z.toNNReal n ∧ ¬after p c r o a b n z}
    let D := {z | z ∈ all ∧ after p c r o a b n z}
    have cover : all ⊆ base ∪ M ∪ D := by
      intro z e
      by_cases charged : after p c r o a b n z
      · exact Or.inr ⟨e,charged⟩
      by_cases old : gone p c r o a b z.toNNReal n
      · exact .inl (.inr ⟨e,old,charged⟩)
      exact .inl (.inl ⟨e.1,old⟩)
    have fee := (measure_union_le base M).trans
      (add_le_add (ih (by omega)) (firstPortion p c r o a b n))
    refine (measure_mono cover).trans ((measure_union_le _ D).trans
      ((add_le_add fee (w.lastPortion d law clk orders (by omega : n ≤ 75))).trans ?_))
    repeat rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (nextPrice s n)

/-- The tariff of §16.3 for the members of one color. -/
theorem bound (seen : tinted A c o y b) :
    volume (misses A c o y a b) ≤ ENNReal.ofReal (3200000000*(s.high:ℝ)) := by
  let n := 0+healSpan+1
  have small : n ≤ 76 := by unfold n; rw [show healSpan=43 by decide]; omega
  have span := w.price d law clk orders small
  let X := before p c (ray s y j) o a b n
  have sub : misses A c o y a b ⊆ X ∪ Set.Ioc (a:ℝ) (beginRim s a:ℝ) := by
    intro z h
    rcases le_or_gt z (beginRim s a:ℝ) with early|late
    · exact .inr ⟨h.1.1,early⟩
    left
    have middle : z ∈ misses A c o y (beginRim s a) b := ⟨⟨late,h.1.2⟩,h.2⟩
    refine ⟨by rwa [ray_zero],?_⟩
    intro all
    have age := missed middle
    have young := (geared s a).trans (age.2.1.trans_le age.2.2)
    obtain ⟨q,real⟩ := w.classify d clk orders (i:=0) (by omega) young le_rfl (by rwa [ray_zero])
    exact all q (Nat.lt_succ_of_le real.1.limited) 0 b age.2.2 le_rfl real
  refine (measure_mono sub).trans ((measure_union_le _ _).trans
    ((add_le_add_left span _).trans ?_))
  rw [Real.volume_Ioc,beginRim,NNReal.coe_add,add_sub_cancel_left]
  push_cast
  rw [←ENNReal.ofReal_add (by positivity) (by positivity),←add_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (by exact_mod_cast tariffRoom 0 (Nat.zero_le _)) (by positivity))

omit law orders in
/-- Stop the grant line at a time cut. All its members have
the color c. -/
theorem cut (early : beginRim s a ≤ u)
    (cap : q ≤ healSpan) (last : t ≤ b) (past : u < t+s.high)
    (h : Kin p c (ray s y j) o (startRim s a) i t q) :
    ∃ k ≤ healSpan, ∃ z ≤ u, u < z+s.high ∧
      tinted A c o ((ray s y j).place k) z := by
  suffices ∀ n : ℕ, ∀ {i t}, i+n = q → t ≤ b → u < t+s.high →
    Kin p c (ray s y j) o (startRim s a) i t q →
    ∃ k ≤ healSpan, ∃ z ≤ u, u < z+s.high ∧
      tinted A c o ((ray s y j).place k) z by
    exact this (q-i) (by have := h.1.distance.1;omega) last past h
  intro n
  induction n with
  | _ =>
    intro i t dist stop recent heir
    have k : i ≤ healSpan := by omega
    rcases le_total t u with done|now
    · exact ⟨i,k,t,done,recent,heir.current.2⟩
    have lim : i ≤ 75 := k.trans (by decide)
    rcases w.priorOrGift d clk lim early stop heir with same|⟨v,vt,r,old,_clear⟩
    · have pos := (limits s).2.2.1.trans_le (limits s).2.2.2.1
      exact ⟨i,k,u,le_rfl,lt_add_of_pos_right _ pos,(same _ ⟨le_rfl,now⟩).current.2⟩
    first
    | have := old.1.distance.1; omega
    | rename_i n ih; exact ih (by omega) (vt.le.trans stop) r old

end Tests

/-- The tests on every short piece of a long interval. -/
def Slices (A : Scene s S D) (c : Bool) (o y : ℤ) (r : Bool) (u b : Time) :=
  ∀ {a t}, u ≤ a → a ≤ t → t ≤ b → t ≤ a+11000000000*s.high → Tests A c o y r a t

theorem Slices.of (h : Locus.Slices A o y j u b) (f : Fixed A) : Slices A c o y j u b :=
  fun e g k l => .of (h e g k l) f

theorem Slices.prefix (h : Slices A c o y j u b) (l : v ≤ b) :
    Slices A c o y j u v := fun f g k => h f g (k.trans l)

theorem dated (paid : volume (misses A c o y a b) ≤ ENNReal.ofReal (3200000000*(s.high:ℝ)))
    (room : a+4000000000*s.high ≤ b) :
    ∃ t, a < t ∧ t ≤ a+4000000000*s.high ∧ tinted A c o y t := by
  by_contra no
  have end₀ := NNReal.coe_le_coe.mpr room
  have sub : Set.Ioc (a:ℝ) ((a+4000000000*s.high:Time):ℝ) ⊆ misses A c o y a b := by
    rintro w ⟨l,h⟩
    have p : 0 ≤ w := (NNReal.coe_nonneg _).trans l.le
    refine ⟨⟨l,h.trans end₀⟩, fun x => no ⟨w.toNNReal,?_,?_,x⟩⟩
    · exact NNReal.coe_lt_coe.mp (by rwa [Real.coe_toNNReal _ p])
    exact NNReal.coe_le_coe.mp (by rwa [Real.coe_toNNReal _ p])
  have bound := (measure_mono sub).trans paid
  rw [Real.volume_Ioc,NNReal.coe_add,NNReal.coe_mul,add_sub_cancel_left] at bound
  have pos : 0 < (s.high:ℝ) := NNReal.coe_pos.mpr ((limits s).2.2.1.trans_le (limits s).2.2.2.1)
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr
    (mul_lt_mul_of_pos_right (by norm_num) pos) |>.not_ge bound

section
variable (d : Protocol p) (law : p.writes) (clk : ClearClock p Boundary.clearDelay)
    (orders : germOrders A)
include d law clk orders

theorem Slices.start (h : Slices A c o y j u b)
    (seen : tinted A c o y b) (e : u ≤ a)
    (l : a+4000000000*s.high ≤ b) (w : b ≤ a+11000000000*s.high) :
    ∃ t, a < t ∧ t ≤ a+4000000000*s.high ∧ tinted A c o y t :=
  dated ((h e (le_self_add.trans l) le_rfl w).bound d law clk orders seen) l

theorem Slices.earlier (h : Slices A c o y j u b)
    (seen : tinted A c o y b) (e : u ≤ a)
    (room : a+4000000000*s.high ≤ b) :
    ∃ t, a < t ∧ t ≤ a+4000000000*s.high ∧ tinted A c o y t := by
  have pos := (limits s).2.2.1.trans_le (limits s).2.2.2.1
  have len : 0 < 7000000000*s.high := by positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (b/(7000000000*s.high))
  have bound := (div_lt_iff₀ len).mp hk
  clear hk
  induction k generalizing b with
  | zero => rw [Nat.cast_zero,zero_mul] at bound; exact (bound.not_ge zero_le).elim
  | succ k ih =>
    by_cases done : b ≤ a+11000000000*s.high
    · exact h.start d law clk orders seen e room done
    have long := lt_of_not_ge done
    let z := b-11000000000*s.high
    have ez : z+11000000000*s.high = b := tsub_add_cancel_of_le (le_add_self.trans long.le)
    have earlier : a ≤ z := le_of_add_le_add_right (long.le.trans ez.ge)
    have step : z+4000000000*s.high ≤ b :=
      (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num : (4000000000:Time) ≤ 11000000000)
        zero_le) _).trans ez.le
    obtain ⟨v,lv,rv,mem⟩ := h.start d law clk orders seen (e.trans earlier) step ez.ge
    by_cases inside : v ≤ a+4000000000*s.high
    · exact ⟨v,earlier.trans_lt lv,inside,mem⟩
    have cost : v+7000000000*s.high ≤ b := by
      have bill := add_le_add_left rv (7000000000*s.high)
      rw [add_assoc,←add_mul,show (4000000000:Time)+7000000000 = 11000000000 by norm_num,ez] at bill
      exact bill
    rw [Nat.cast_succ,add_mul,one_mul] at bound
    exact ih (h.prefix (rv.trans step)) mem (le_of_not_ge inside)
      (lt_of_add_lt_add_right (cost.trans_lt bound))

/-- A member of the color c at the end has an ancestor of its color, in
the healing span and less than one upper dwell before any earlier date. -/
theorem Slices.wall (h : Slices A c o y j a b) (seen : tinted A c o y b)
    (openAt : a+4*s.high ≤ u) (closeAt : u < b) :
    ∃ k ≤ healSpan, ∃ z ≤ u, u < z+s.high ∧
      tinted A c o ((ray s y j).place k) z := by
  obtain ⟨m,eq⟩ := exists_add_of_le openAt
  let l := a+m
  have before : l+4*s.high = u := by unfold l;rw [add_right_comm,eq]
  have al : a ≤ l := le_self_add
  have lu : l ≤ u := le_self_add.trans before.le
  obtain ⟨t,ut,tb,span,mem⟩ : ∃ t, u < t ∧ t ≤ b ∧ t ≤ u+4000000000*s.high ∧ tinted A c o y t := by
    rcases le_total b (u+4000000000*s.high) with near|far
    · exact ⟨b,closeAt,le_rfl,near,seen⟩
    obtain ⟨t,ut,span,mem⟩ := h.earlier d law clk orders seen (al.trans lu) far
    exact ⟨t,ut,span.trans far,span,mem⟩
  have short : t ≤ l+11000000000*s.high := by
    refine span.trans ?_
    rw [←before, add_assoc,←add_mul]
    gcongr
    norm_num
  have tests := h al (lu.trans ut.le) tb short
  have warm : beginRim s l ≤ u := before.le
  obtain ⟨q,k⟩ := tests.classify d clk orders (by decide : 0 ≤ 75)
    ((geared s l).trans (warm.trans_lt ut)) le_rfl (by rwa [ray_zero])
  exact tests.cut d clk warm (by simpa using k.1.limited)
    le_rfl (ut.trans_le le_self_add) k

end

end
end Gacs.Paper.Seventeen.Locus.Tint
