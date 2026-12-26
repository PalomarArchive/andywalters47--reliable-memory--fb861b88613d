module

public import Bind22.EndLong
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

/-! The count with the collapse at the wall in it. Before the collapse Z the stub stands, so only pitches that have used up
their mark are empty. After it the stub may be empty too, but the row closes for good once it is full, so no loss is worn.
A third worn loss comes 1,525,000 dwells after the first. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Front
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open scoped Classical
noncomputable section

/-- The time to fill the row after the collapse, while n of N marks are open. -/
def refit (N Far n : ℕ) : ℕ := 2600*(N-n+Far)+100

/-- What n open marks may cost after the collapse. -/
def rest (N Far : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => rest N Far n+(refit N Far (n+1)+34200)

/-- The time to fill the row before the collapse, with what a worn loss needs. -/
def seat (N n : ℕ) : ℕ := 2600*(N-n+1)+1401

/-- When one more worn loss is possible. -/
def allowed (N n k : ℕ) : Prop := k < 4 ∧ (k < 2 ∨ 11 ≤ N-n)

instance (N n k : ℕ) : Decidable (allowed N n k) := by unfold allowed; infer_instance

/-- What is left to pay before the collapse, with n marks open and k worn losses used. -/
def due (N Far : ℕ) : ℕ → ℕ → ℕ
  | 0, k => max (seat N 0+51700+rest N Far 0+276100) (if allowed N 0 k then 276100+51700+rest N Far 0+276100 else 0)
  | n+1, k => max (max (seat N (n+1)+51700+rest N Far (n+1)+276100)
      (if allowed N (n+1) k then 276100+51700+rest N Far (n+1)+276100 else 0))
      (max (seat N (n+1)+34200+due N Far n k) (if allowed N (n+1) k then 276100+22900+due N Far n (k+1) else 0))

variable {N Far : ℕ}

theorem due_wall (n k : ℕ) : seat N n+51700+rest N Far n+276100 ≤ due N Far n k := by
  cases n
  · exact le_max_left _ _
  exact (le_max_left _ _).trans (le_max_left _ _)

theorem due_wall_worn {n k : ℕ} (h : allowed N n k) : 276100+51700+rest N Far n+276100 ≤ due N Far n k := by
  cases n
  · exact (by rw [ite_eq_left h] : _ = _).le.trans (le_max_right _ _)
  exact ((by rw [ite_eq_left h] : _ = _).le.trans (le_max_right _ _)).trans (le_max_left _ _)

theorem due_mono (k : ℕ) : Monotone fun n => due N Far n k := monotone_nat_of_le_succ fun _ =>
  (Nat.le_add_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))

theorem due_mark {m n : ℕ} (k : ℕ) (lt : m < n) : seat N n+34200+due N Far m k ≤ due N Far n k := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  exact (Nat.add_le_add_left (due_mono k (show m ≤ n by omega)) _).trans ((le_max_left _ _).trans (le_max_right _ _))

theorem due_worn {m n k : ℕ} (lt : m < n) (h : allowed N n k) : 276100+22900+due N Far m (k+1) ≤ due N Far n k := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  exact (Nat.add_le_add_left (due_mono (k+1) (show m ≤ n by omega)) _).trans
    (((by rw [ite_eq_left h] : _ = _).le.trans (le_max_right _ _)).trans (le_max_right _ _))

theorem rest_mark {m n : ℕ} (lt : m < n) : rest N Far m+(refit N Far n+34200) ≤ rest N Far n := by
  have mono : Monotone (rest N Far) := monotone_nat_of_le_succ fun n => Nat.le_add_right _ _
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  exact Nat.add_le_add_right (mono (by omega)) _

section
variable {ι : Type*} {h s₀ T Z : ℝ} {I : Finset ι} {D : ι → ℝ} {Loss Worn : ℝ → Prop}

/-- The marks still open at s. -/
def still (I : Finset ι) (D : ι → ℝ) (h s : ℝ) : Finset ι := I.filter fun i => s < D i+22900*h

theorem still_anti {s s' : ℝ} (le : s ≤ s') : still I D h s' ⊆ still I D h s := fun i hi => by
  obtain ⟨a,b⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨a,le.trans_lt b⟩

theorem still_drop {s s' : ℝ} {i : ι} (hi : i ∈ still I D h s) (le : s ≤ s') (ge : D i+22900*h ≤ s') :
    (still I D h s').card < (still I D h s).card :=
  Finset.card_lt_card ⟨still_anti le,fun sub => absurd (Finset.mem_filter.mp (sub hi)).2 (not_lt.mpr ge)⟩

variable (pos : 0 < h)
  (first : ∀ s, (∃ w, Loss w ∧ s < w ∧ w ≤ T) → ∃ w, Loss w ∧ s < w ∧ w ≤ T ∧ ∀ w', Loss w' → s < w' → w ≤ w')
  (near₀ : ∀ w, Loss w → s₀ < w → w ≤ T → (∃ i ∈ I, D i ≤ w+11300*h ∧ w ≤ D i+22900*h) ∨
    (w ≤ Z+29000*h ∧ Z ≤ w+22700*h))
  (fast : ∀ s w, s₀ ≤ s → Z+29000*h ≤ s → Loss w → s < w → w ≤ T → (∀ w', Loss w' → s < w' → w ≤ w') →
    w ≤ s+(refit N Far (I.filter (s < D ·)).card:ℝ)*h)
include pos first near₀ fast

/-- After the collapse. -/
theorem quiet_after (n : ℕ) : ∀ s, (still I D h s).card = n → s₀ ≤ s → Z+29000*h ≤ s →
    s+(rest N Far n+276100)*h ≤ T → ∃ x, s₀ ≤ x ∧ x+276100*h ≤ T ∧ ∀ w, Loss w → x < w → x+276100*h < w := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hn ss Zs fits
  have paid : (0:ℝ) ≤ rest N Far n*h := by positivity
  have free : s+276100*h ≤ T := by linarith
  by_cases bad : ∃ w, Loss w ∧ s < w ∧ w ≤ s+276100*h
  swap
  · push Not at bad
    exact ⟨s,ss,free,bad⟩
  obtain ⟨w₁,l₁,sw₁,w₁s⟩ := bad
  obtain ⟨w,lw,sw,wT,min₀⟩ := first s ⟨w₁,l₁,sw₁,w₁s.trans free⟩
  obtain ⟨i₀,hi₀,a₀,b₀⟩ := (near₀ w lw (ss.trans_lt sw) wT).resolve_right fun g => by linarith [g.1]
  obtain ⟨i,hi,low⟩ := Finset.exists_min_image (still I D h s) D ⟨i₀,Finset.mem_filter.mpr ⟨hi₀,sw.trans_le b₀⟩⟩
  have iw : D i ≤ w+11300*h := (low i₀ (Finset.mem_filter.mpr ⟨hi₀,sw.trans_le b₀⟩)).trans a₀
  have after : s < D i+22900*h := (Finset.mem_filter.mp hi).2
  have rp : (0:ℝ) ≤ refit N Far n*h := by positivity
  have soon : D i ≤ s+(refit N Far n+11300)*h := by
    by_contra! g
    have all : still I D h s ⊆ I.filter (s < D ·) := fun k hk =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1,by linarith [low k hk]⟩
    have q := fast s w ss Zs lw sw wT min₀
    have : (refit N Far (I.filter (s < D ·)).card:ℝ) ≤ refit N Far n := by
      have := Finset.card_le_card all
      exact_mod_cast (show refit N Far _ ≤ refit N Far n by unfold refit; omega)
    have := mul_le_mul_of_nonneg_right this pos.le
    linarith
  have lt := still_drop hi after.le le_rfl
  rw [hn] at lt
  refine ih _ lt _ rfl (ss.trans after.le) (Zs.trans after.le) ?_
  have := mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℝ)).mpr (rest_mark (N:=N) (Far:=Far) lt)) pos.le
  push_cast at this
  linarith

/-- Before the collapse. -/
theorem quiet_before (size : I.card ≤ N) (N19 : N ≤ 19)
    (late : ∀ s w, s₀ ≤ s → s+22700*h < Z → Loss w → s < w → w ≤ T → (∀ w', Loss w' → s < w' → w ≤ w') →
      s+(seat N (I.filter (s < D ·)).card:ℝ)*h < w → Worn w)
    (own : ∀ w, Worn w → s₀ < w → w ≤ T → (∃ i ∈ I, D i ≤ w ∧ w ≤ D i+22900*h) ∨ (w ≤ Z+29000*h ∧ Z ≤ w+22700*h))
    (few : ∀ S : Finset ℝ, (∀ o ∈ S, Worn o ∧ s₀ < o ∧ o ≤ T) → S.card ≤ 4)
    (apart : ∀ a b c, Worn a → Worn b → Worn c → s₀ < a → a < b → b < c → c ≤ T → a+1525000*h ≤ c)
    (room : s₀+(due N Far N 0:ℝ)*h ≤ T) :
    ∃ x, s₀ ≤ x ∧ x+276100*h ≤ T ∧ ∀ w, Loss w → x < w → x+276100*h < w := by
  have cap (s : ℝ) : (still I D h s).card ≤ N := (Finset.card_le_card (Finset.filter_subset _ _)).trans size
  have main : ∀ n, ∀ s, ∀ S : Finset ℝ, (still I D h s).card = n → s₀ ≤ s → (∀ o ∈ S, Worn o ∧ s₀ < o ∧ o ≤ T ∧ o ≤ s) →
      (S.card = 1 → ∃ a ∈ S, s ≤ a+(88000*(N-n:ℕ)+22900)*h) →
      (S.card = 2 → ∃ a ∈ S, ∃ b ∈ S, a < b ∧ s ≤ a+(88000*(N-n:ℕ)+321900)*h) → (3 ≤ S.card → 11 ≤ N-n) →
      s+(due N Far n S.card:ℝ)*h ≤ T →
      ∃ x, s₀ ≤ x ∧ x+276100*h ≤ T ∧ ∀ w, Loss w → x < w → x+276100*h < w := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro s S hn ss worn one two three fits
    have top : n ≤ N := hn ▸ cap s
    have wall := mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℝ)).mpr (due_wall (N:=N) (Far:=Far) n S.card)) pos.le
    push_cast at wall
    have sp : (0:ℝ) ≤ seat N n*h := by positivity
    have rp : (0:ℝ) ≤ rest N Far n*h := by positivity
    have free : s+276100*h ≤ T := by linarith
    -- the jump over the collapse
    have jump {s' : ℝ} (le : s ≤ s') (Zs : Z+29000*h ≤ s') (fits' : s'+(rest N Far n+276100)*h ≤ T) :
        ∃ x, s₀ ≤ x ∧ x+276100*h ≤ T ∧ ∀ w, Loss w → x < w → x+276100*h < w := by
      refine quiet_after (N:=N) (Far:=Far) pos first near₀ fast _ s' rfl (ss.trans le) Zs (le_trans ?_ fits')
      have mono : Monotone (rest N Far) := monotone_nat_of_le_succ fun n => Nat.le_add_right _ _
      have : (rest N Far (still I D h s').card:ℝ) ≤ rest N Far n := by
        exact_mod_cast mono (hn ▸ Finset.card_le_card (still_anti le))
      have := mul_le_mul_of_nonneg_right this pos.le
      linarith
    rcases le_or_gt Z (s+22700*h) with over|before
    · exact jump (le_max_left s (Z+29000*h)) (le_max_right _ _)
        (by rcases max_choice s (Z+29000*h) with e|e <;> rw [e] <;> linarith)
    by_cases bad : ∃ w, Loss w ∧ s < w ∧ w ≤ s+276100*h
    swap
    · push Not at bad
      exact ⟨s,ss,free,bad⟩
    obtain ⟨w₁,l₁,sw₁,w₁s⟩ := bad
    obtain ⟨w,lw,sw,wT,min₀⟩ := first s ⟨w₁,l₁,sw₁,w₁s.trans free⟩
    have ws : w ≤ s+276100*h := (min₀ w₁ l₁ sw₁).trans w₁s
    have seat_le : (seat N n:ℝ)*h ≤ 53401*h := by
      refine mul_le_mul_of_nonneg_right ?_ pos.le
      exact_mod_cast (show seat N n ≤ 53401 by unfold seat; omega)
    have grow {m : ℕ} (lt : m < n) : (88000:ℝ)*(N-n:ℕ)*h+88000*h ≤ 88000*(N-m:ℕ)*h := by
      have : ((N-n:ℕ):ℝ)+1 ≤ (N-m:ℕ) := by exact_mod_cast (show N-n+1 ≤ N-m by omega)
      nlinarith [mul_le_mul_of_nonneg_right this pos.le]
    by_cases soon : ∃ i ∈ still I D h s, D i ≤ s+(seat N n+11300)*h
    · obtain ⟨i,hi,near⟩ := soon
      have after : s < D i+22900*h := (Finset.mem_filter.mp hi).2
      have lt := still_drop hi after.le le_rfl
      rw [hn] at lt
      have g := grow lt
      refine ih _ lt (D i+22900*h) S rfl (ss.trans after.le) (fun o ho => ?_) (fun e => ?_) (fun e => ?_)
        (fun e => (three e).trans (by omega)) ?_
      · obtain ⟨p,q,r,t⟩ := worn o ho
        exact ⟨p,q,r,t.trans after.le⟩
      · obtain ⟨a,ha,le⟩ := one e
        exact ⟨a,ha,by linarith⟩
      · obtain ⟨a,ha,b,hb,ab,le⟩ := two e
        exact ⟨a,ha,b,hb,ab,by linarith⟩
      have := mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℝ)).mpr (due_mark (N:=N) (Far:=Far) S.card lt)) pos.le
      push_cast at this
      linarith
    push Not at soon
    have all : still I D h s ⊆ I.filter (s < D ·) := fun k hk =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1,by linarith [soon k hk]⟩
    rcases le_or_gt w (s+seat N n*h) with quick|slow
    · -- not worn, so it is the collapse
      obtain ⟨a,b⟩ := (near₀ w lw (ss.trans_lt sw) wT).resolve_left fun ⟨i,hi,p,q⟩ => by
        have := soon i (Finset.mem_filter.mpr ⟨hi,sw.trans_le q⟩)
        linarith
      exact jump (by linarith : s ≤ Z+29000*h) le_rfl (by linarith)
    have old : Worn w := by
      refine late s w ss before lw sw wT min₀ (lt_of_le_of_lt ?_ slow)
      have : (seat N (I.filter (s < D ·)).card:ℝ) ≤ seat N n := by
        have := Finset.card_le_card all
        exact_mod_cast (show seat N _ ≤ seat N n by unfold seat; omega)
      have := mul_le_mul_of_nonneg_right this pos.le
      linarith
    have new : w ∉ S := fun mem => absurd (worn w mem).2.2.2 (not_le.mpr sw)
    have ok : allowed N n S.card := by
      constructor
      · have := few (insert w S) fun o ho => by
          rcases Finset.mem_insert.mp ho with rfl|ho
          · exact ⟨old,ss.trans_lt sw,wT⟩
          exact ⟨(worn o ho).1,(worn o ho).2.1,(worn o ho).2.2.1⟩
        rw [Finset.card_insert_of_notMem new] at this
        omega
      rcases (show S.card < 2 ∨ S.card = 2 ∨ 3 ≤ S.card by omega) with e|e|e
      · exact .inl e
      swap
      · exact .inr (three e)
      right
      obtain ⟨a,ha,b,hb,ab,le⟩ := two e
      have far := apart a b w (worn a ha).1 (worn b hb).1 old (worn a ha).2.1 ab ((worn b hb).2.2.2.trans_lt sw) wT
      by_contra! lt
      have : ((N-n:ℕ):ℝ) ≤ 10 := by exact_mod_cast (show N-n ≤ 10 by omega)
      have := mul_le_mul_of_nonneg_right this pos.le
      linarith
    rcases own w old (ss.trans_lt sw) wT with ⟨i,hi,p,q⟩|⟨a,b⟩
    swap
    · have := mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℝ)).mpr (due_wall_worn (N:=N) (Far:=Far) ok)) pos.le
      push_cast at this
      exact jump (by linarith : s ≤ Z+29000*h) le_rfl (by linarith)
    have after : s < D i+22900*h := sw.trans_le q
    have lt := still_drop (Finset.mem_filter.mpr ⟨hi,after⟩) after.le le_rfl
    rw [hn] at lt
    have g := grow lt
    have card := Finset.card_insert_of_notMem new
    refine ih _ lt (D i+22900*h) (insert w S) rfl (ss.trans after.le) (fun o ho => ?_) (fun e => ?_) (fun e => ?_)
      (fun e => ?_) ?_
    · rcases Finset.mem_insert.mp ho with rfl|ho
      · exact ⟨old,ss.trans_lt sw,wT,q⟩
      obtain ⟨p,q,r,t⟩ := worn o ho
      exact ⟨p,q,r,t.trans after.le⟩
    · refine ⟨w,Finset.mem_insert_self _ _,?_⟩
      have : (0:ℝ) ≤ 88000*(N-n:ℕ)*h := by positivity
      linarith
    · obtain ⟨a,ha,le⟩ := one (by omega)
      exact ⟨a,Finset.mem_insert_of_mem ha,w,Finset.mem_insert_self _ _,(worn a ha).2.2.2.trans_lt sw,by linarith⟩
    · rcases ok.2 with e'|e'
      · omega
      omega
    rw [card]
    have := mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℝ)).mpr (due_worn (N:=N) (Far:=Far) lt ok)) pos.le
    push_cast at this
    linarith
  refine main _ s₀ ∅ rfl le_rfl (by simp) (by simp) (by simp) (by simp) (le_trans ?_ room)
  have := mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℝ)).mpr (due_mono (N:=N) (Far:=Far) 0 (cap s₀))) pos.le
  simp only [Finset.card_empty]
  linarith
end

/-- The account for 18 struck pitches, one standing layerOn and a stub of 21, from 77,000 to 3,050,000 dwells after v. -/
theorem due_full : due 19 21 19 0 ≤ 2973000 := by decide +kernel
end
end Gacs.Paper.Frontier.Front
