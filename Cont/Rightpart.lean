module

public import Cont.Rightland
public import Cont.Landed

/-! **The land of a right sender, for any number of pitches and any part of its window.** The conditions of `right_arm` which do not speak of
the cells beyond the target are collected in `Rightsite`; from them `Land'` and `Ground'` follow for the first N' pitches on each interval on
which the cells beyond pitch N' make no strong wish. So the arm can be led to pitch Q-1 under a condition on the cells up to two
bodies beyond the target cell only, and its last step can be taken in a short interval in which the cells further out are silent.

WARNING, as in `Leftland`: `L : Law j.s j.M` contains the candidate rules R1-R3. This says nothing about the present machine. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {o y : ℤ} {a N m₀ m₁ n N' : ℕ} {t v₀ lo a₀ a₁ t₁ : Time}

structure Rightsite (j : Stage p d) (o : ℤ) (a N m₀ n : ℕ) (lo : Time) : Prop where
  sites : ∀ y, o-((j.s.Q:ℤ)+1)*j.s.B < y → y < o → ∀ i : ℤ, |i| ≤ j.s.Q → Ext.Site j (pt j y i) a N
  clean : ∀ z, o-(j.s.Q:ℤ)*j.s.B < z → z < o+(j.s.Q:ℤ)*j.s.B → Clean j z a N
  wide : 160000000000000000 ≤ j.s.Q
  st : ∀ i, i ≤ N → upright j o (date a i)
  late : Ext.clearN j ≤ m₀
  nN : n ≤ N
  fit : Ext.clearN j+warmup j ≤ N
  warm : j.M.P.upper < date a m₀
  P : Clean j o a N
  A : armSites j o a N
  dry : j.rimClear o lo (date a N)
  l₀ : lo+j.s.high < date a 0
  K : 4096 ≤ j.s.plan.K
  calm : bareN j ≤ m₀
  empty : ∀ i, m₀ ≤ i → i ≤ n → ∀ z, o-2*((j.s.Q:ℤ)*j.s.B) < z → z ≤ o-(j.s.Q:ℤ)*j.s.B → bare j z (date a i)
  safe : ∀ y, o-((j.s.Q:ℤ)+3)*j.s.B < y → y ≤ o → ∀ q, date a m₀ ≤ q → q ≤ date a n → guard j.M j.h y q true
  rear : ∀ y, |y-o| ≤ (j.s.B:ℤ) → ∀ q, date a m₀ ≤ q → q ≤ date a n → guard j.M j.h y q true
  still : ∀ y, o-((j.s.Q:ℤ)+1)*j.s.B < y → y < o → ∀ q, date a m₀ ≤ q → q ≤ date a n → Meek j y q

namespace Rightsite
variable (S : Rightsite j o a N m₀ n lo) (L : Law j.s j.M) (cell : L.cell = j.cell)
include S cell

theorem kinds : ∀ y, landIn j.M.B o false j.s.Q y → ∀ q, date a m₀ ≤ q → q ≤ date a n → j.M.L.present (j.h y q) →
    mild false (L.at' j.h y q).kind ∨ ((j.M.B:ℤ) ∣ y-o ∧ (L.at' j.h y q).kind = .growth false) := by
  have data_eq : ∀ y q, L.at' j.h y q = j.data y q := fun y q => by unfold Law.at'; rw [cell]
  have mb : (j.M.B:ℤ) = j.s.B := rfl
  intro y g q l u _
  simp only [landIn,Bool.false_eq_true,ite_false,mb] at g
  have sq := (S.still y g.1 g.2 q l u).1
  obtain ⟨i,i0,i1,_,eq⟩ := at_date l u
  have same : j.data y q = j.data y (date a i) := by unfold Stage.data; rw [eq y]
  rw [same] at sq
  rw [data_eq,same]
  have := S.late
  have := S.nN
  rcases Ext.kinds_left S.sites S.clean S.wide S.st (n := i) (by omega) (by omega) S.fit (S.empty i i0 i1) (y := y) sq g.1 g.2 with h|⟨h,k,_,_,yk,_⟩
  · exact .inl h
  · refine .inr ⟨⟨k-j.s.Q,?_⟩,h⟩
    rw [yk,mb]; unfold pt; ring

omit S cell in
theorem zone_le (h : N' ≤ j.s.Q) (g : zone j.M.B o false N' y) : o-((j.s.Q:ℤ)+3)*j.s.B < y ∧ y < o := by
  have mb : (j.M.B:ℤ) = j.s.B := rfl
  have B0 : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have : ((N':ℤ)+3)*j.s.B ≤ ((j.s.Q:ℤ)+3)*j.s.B := mul_le_mul_of_nonneg_right (by omega) B0.le
  simp only [zone,Bool.false_eq_true,ite_false,mb] at g
  exact ⟨by linarith [g.1],g.2⟩

omit S cell in
theorem land_le (h : N' ≤ j.s.Q) (g : landIn j.M.B o false N' y) : landIn j.M.B o false j.s.Q y := by
  have mb : (j.M.B:ℤ) = j.s.B := rfl
  have B0 : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have : ((N':ℤ)+1)*j.s.B ≤ ((j.s.Q:ℤ)+1)*j.s.B := mul_le_mul_of_nonneg_right (by omega) B0.le
  simp only [landIn,Bool.false_eq_true,ite_false,mb] at g ⊢
  exact ⟨by linarith [g.1],g.2⟩

theorem word (h : N' ≤ j.s.Q) (g : zone j.M.B o false N' y) {σ : Time} (l : date a m₀ < σ) (u : σ ≤ date a n) (b : Ten.birth j.M.L j.h y σ) :
    plainWord (L.at' j.h y σ) := by
  have data_eq : ∀ y q, L.at' j.h y q = j.data y q := fun y q => by unfold Law.at'; rw [cell]
  have z := zone_le h g
  rw [data_eq]
  exact stage_word (S.warm.trans l) (S.safe y z.1 z.2.le σ l.le u) b

/-- **The land up to pitch N'**, on an interval without strong wishes from beyond it. -/
theorem land (h : N' ≤ j.s.Q) (l₁ : date a m₀ ≤ a₀) (u₁ : t₁ ≤ date a n) (lead : a₀+4*j.M.P.upper ≤ a₁)
    (west : ∀ y, o-((N':ℤ)+3)*j.s.B < y → y ≤ o-((N':ℤ)+1)*j.s.B → ∀ q, a₀ ≤ q → q ≤ t₁ → j.M.L.present (j.h y q) →
      glimpsed j.M j.h (o-(N':ℤ)*j.s.B) false y q → ¬announces (L.look j.h y q) true ∧ ¬growingTo (L.look j.h y q) true) :
    Land' L j.h o false N' a₁ t₁ := by
  have B0 : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have data_eq : ∀ y q, L.at' j.h y q = j.data y q := fun y q => by unfold Law.at'; rw [cell]
  have mb : (j.M.B:ℤ) = j.s.B := rfl
  have pa : ∀ m : ℕ, pitchAt j.M o false m = o-(m:ℤ)*j.s.B := fun m => rfl
  have e3 : ((j.s.Q:ℤ)+3)*j.s.B = (j.s.Q:ℤ)*j.s.B+3*j.s.B := by ring
  have Q0 : 0 ≤ (j.s.Q:ℤ)*j.s.B := by positivity
  have l₂ : date a m₀ ≤ a₁ := l₁.trans (le_self_add.trans lead)
  have warm := S.warm
  have clear : ∀ y, (y = o ∨ zone j.M.B o false N' y) → ∀ q, a₀ ≤ q → q ≤ t₁ → guard j.M j.h y q true := by
    rintro y (rfl|g) q l u
    · exact S.safe _ (by rw [e3]; linarith) le_rfl q (l₁.trans l) (u.trans u₁)
    · exact S.safe y (zone_le h g).1 (zone_le h g).2.le q (l₁.trans l) (u.trans u₁)
  refine Land'.of_kinds (a₀ := a₀) j.ok.2 j.ground.regular (limits j.s).2.2.2.2 j.fills.vacancy
      (by have := j.fills.rule; rwa [show (fun v => Control.raw (L.cell v)) = j.issuer.fields by rw [cell]; rfl])
      lead clear (fun y g q l u => S.rear y g q (l₁.trans l) (u.trans u₁)) (fun y g q l u on => S.kinds L cell y (land_le h g) q (l₁.trans l) (u.trans u₁) on)
      (fun y g q l u b => ?_) (fun y g σ l u b => S.word L cell h g (l₁.trans_lt l) (u.trans u₁) b)
      (fun y g q l u _ germ wk => ?_) (fun _ y g e l u c => ?_) (fun y g ng q l u on see => ?_)
  · have g' := inner_zone (inner1_inner g)
    exact stage_source L cell (warm.trans_le (l₂.trans l.le)) (clear y (.inr g') q ((le_self_add.trans lead).trans l.le) u) b
  · rw [data_eq] at germ ⊢
    have c := clear y (.inr (zone1_zone g))
    have m := germ_mute (j := j) (a := a₀) (warm.trans_le l₁)
      (le_trans (by gcongr; exact le_mul_of_one_le_left zero_le (by norm_num)) (lead.trans l))
      (fun τ l' u' => c τ l' (u'.trans u)) germ (by rw [← cell]; exact wk)
    have cut := S.P.fund.fit.2
    have cs : shrinkAges = 10200000000 := rfl
    rw [cs] at cut
    have q := (stages j.s).1
    omega
  · have g' := land_le h g
    simp only [landIn,Bool.false_eq_true,ite_false,mb] at g'
    rw [data_eq] at c ⊢
    exact (S.still y g'.1 g'.2 e (l₁.trans l) (u.trans u₁)).2 c
  · obtain ⟨q',q1,q2,_,v⟩ := see
    rw [pa] at v
    have g' := g
    simp only [zone,Bool.false_eq_true,ite_false,mb] at g'
    have w := west y g'.1 (by
      by_contra! c
      refine ng ?_
      simp only [landIn,Bool.false_eq_true,ite_false,mb]
      exact ⟨c,g'.2⟩) q l u on ⟨q',q1,q2,v⟩
    exact ⟨w.1,fun _ => w.2⟩

/-- A cell in the land makes no strong wish. -/
theorem soft (g : landIn j.M.B o false j.s.Q y) {q : Time} (l : date a m₀ ≤ q) (u : q ≤ date a n) (on : j.M.L.present (j.h y q)) :
    ¬announces (L.look j.h y q) true ∧ ¬growingTo (L.look j.h y q) true := by
  have data_eq : ∀ y q, L.at' j.h y q = j.data y q := fun y q => by unfold Law.at'; rw [cell]
  have mb : (j.M.B:ℤ) = j.s.B := rfl
  have kd := S.kinds L cell y g q l u on
  simp only [landIn,Bool.false_eq_true,ite_false,mb] at g
  have m := S.still y g.1 g.2 q l u
  have := soft_kind (k := false) (i := L.look j.h y q) (fun e => by
    have e' : (L.at' j.h y q).kind = .member := e
    rcases kd with c|c
    · rw [e'] at c; exact not_mild_member false c
    · exact Kind.noConfusion (e'.symm.trans c.2)) (fun _ x => by
    rcases x with x|x
    · have x' : (L.at' j.h y q).kind = .channel true := x
      change ¬((L.at' j.h y q).core.val.growing true = true ∧ growAt j.s < (L.at' j.h y q).core.val.age.val ∧ (L.at' j.h y q).core.val.age.val ≤ stopAt j.s)
      rw [data_eq] at x' ⊢
      exact m.2 x'
    · have x' : (L.at' j.h y q).kind = .growth true := x
      rw [data_eq] at x'
      exact (m.1 x').elim)
  exact ⟨this.1,this.2 rfl⟩

/-- **The ground up to pitch N'.** -/
theorem ground (h : N' ≤ j.s.Q) (l₂ : date a m₀+2*j.M.P.upper ≤ a₁) (u₁ : t₁ ≤ date a n)
    (idle : ∀ k : ℕ, 1 ≤ k → k ≤ j.s.Q → ∀ q, a₁ ≤ q → q ≤ a₁+j.s.high → (j.data (o-k*j.s.B) q).kind ≠ .growth false) :
    Ground' L j.h o false (endAddr j.s false) N' j.s.Q a₁ t₁ := by
  have B0 : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have data_eq : ∀ y q, L.at' j.h y q = j.data y q := fun y q => by unfold Law.at'; rw [cell]
  have mb : (j.M.B:ℤ) = j.s.B := rfl
  have pa : ∀ m : ℕ, pitchAt j.M o false m = o-(m:ℤ)*j.s.B := fun m => rfl
  have e1 : ((j.s.Q:ℤ)+1)*j.s.B = (j.s.Q:ℤ)*j.s.B+j.s.B := by ring
  have pin : ∀ m, m+1 ≤ N' → landIn j.M.B o false j.s.Q (pitchAt j.M o false (m+1)) := by
    intro m h'
    have h1 : ((m+1:ℕ):ℤ)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast h'.trans h) B0.le
    have h0 : (1:ℤ)*j.s.B ≤ ((m+1:ℕ):ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by push_cast; omega) B0.le
    simp only [landIn,Bool.false_eq_true,ite_false,mb,pa]
    constructor <;> linarith
  have late := S.late
  have calm := S.calm
  have nN := S.nN
  refine Ground'.of_kinds (a₀ := date a m₀) j.ok.2 j.ground.regular l₂ (span_end j.s false)
      (fun k k1 kQ q l u => by rw [data_eq,pa]; exact idle k k1 (kQ.trans h) q l u)
      (fun m h' τ l u => ?_) (fun y g q l u on => S.kinds L cell y (land_le h g) q l (u.trans u₁) on)
      (fun m h' σ l u b => (S.word L cell le_rfl (inner_zone (pin m h')) l (u.trans u₁) b).1.1)
      (fun m h' e l u c => ?_)
  · have z := zone_le le_rfl (inner_zone (pin m h'))
    exact S.safe _ z.1 z.2.le τ l (u.trans u₁)
  rintro ⟨_,low,_⟩
  have g := pin m h'
  simp only [landIn,Bool.false_eq_true,ite_false,mb] at g
  obtain ⟨i,i0,i1,_,eq⟩ := at_date l (u.trans u₁)
  have same : j.data (pitchAt j.M o false (m+1)) e = j.data (pitchAt j.M o false (m+1)) (date a i) := by
    unfold Stage.data; rw [eq]
  rw [data_eq,same] at c low
  have mQ : ((m+1:ℕ):ℤ)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast h'.trans h) B0.le
  have s1 : sign false = -1 := rfl
  obtain ⟨k,k0,kQ,yk,ad⟩ := Ext.arm_of_row (D := false) (S.sites _ g.1 g.2) S.clean S.wide S.st
    (y := pitchAt j.M o false (m+1)) (n := i) (by rw [s1,pa]; linarith) (by rw [s1]; linarith [g.2]) (by omega) (by omega) S.fit (.inl c)
  have km : k = (j.s.Q:ℤ)-(m+1:ℕ) := by
    rw [pa,s1] at yk
    unfold pt at yk
    have : ((j.s.Q:ℤ)-(m+1:ℕ))*j.s.B = k*j.s.B := by linarith
    exact (mul_right_cancel₀ B0.ne' this).symm
  have sp : Ext.spot j (endOf j o false) false ((m+1:ℕ):ℤ) = pitchAt j.M o false (m+1) := by
    rw [pa]
    show pt j (pt j o 0) (-1*((m+1:ℕ):ℤ)) = _
    unfold pt; ring
  have on : Ext.onAt j (endOf j o false) false a (m+1) i := by
    refine ⟨by rw [sp]; exact .inl c,?_⟩
    rw [sp]
    unfold away
    rw [ad,km,s1]
    have ea : endAddr j.s false = 0 := rfl
    simp only [Bool.false_eq_true,ite_false]
    push_cast
    omega
  have gr := S.P.channels S.A S.dry S.l₀ S.K S.wide (n := i) (by omega) (by omega) on (by
    unfold Ext.ageAt
    rw [sp]
    have w : growAt j.s < (j.data (pitchAt j.M o false (m+1)) (date a i)).core.val.age.val := low
    have e2 : Ext.ageOf j (pitchAt j.M o false (m+1)) (date a i) =
      (j.data (pitchAt j.M o false (m+1)) (date a i)).core.val.age.val := rfl
    rw [e2]
    exact (Nat.sub_le _ _).trans_lt w)
  rw [sp] at gr
  exact Kind.noConfusion (c.symm.trans gr)

end Rightsite

end
end Gacs.Paper.SteadyBirth
