module

public import Cont.Scarturn
public import Cont.Goneloose

/-! **A row in the last part of its period is gone soon.** The claims of a clean strip without conversions are young, or at most B ages
short of the turn. Then the base is bare within `swiftB`: about 132·B upper dwells for the rest of the old period, and one new period. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Gacs.Paper.Frontier.Stage.Pending Gacs.Paper.Frontier.Stage.Ballot
open Gacs.Paper.Frontier.Stage.Doom Gacs.Paper.Frontier.WorkBand Gacs.Paper.Frontier.WorkBand.Cycle Gap15 Control
open scoped Classical ENNReal
noncomputable section
section any
variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m B y : ℕ} {T M w₀ : ℕ} {lo : Time}

/-- All claims are at most y ages after the turn, or at most B ages before it. -/
def nearTurn (j : Stage p d) (z : ℤ) (a y B i : ℕ) : Prop :=
  ∀ k, claim j z k (date a i) → rowAge j z a k i ≤ y ∨ j.s.U ≤ rowAge j z a k i+B

theorem period_big (F : funded j.s) (K : 4096 ≤ j.s.plan.K) (R : 10000000000000000 ≤ j.s.plan.R) : 1000000000000000*j.s.Q ≤ j.s.U := by
  have h := period_long F K
  have h' := Nat.mul_le_mul_right j.s.Q R
  omega

theorem compute_half (_F : funded j.s) : 2*j.s.compute ≤ j.s.U := by
  have eU : j.s.U = (2*j.s.plan.K+1)*(j.s.plan.R*j.s.next.P*j.s.Q)+13*j.s.Q := by
    unfold Level.U Level.stop Level.growing Level.process Level.compute
    ring
  have eC : j.s.compute = j.s.plan.K*(j.s.plan.R*j.s.next.P*j.s.Q) := by
    unfold Level.compute
    ring
  generalize j.s.plan.R*j.s.next.P*j.s.Q = X at *
  have : (2*j.s.plan.K+1)*X = 2*(j.s.plan.K*X)+X := by ring
  omega

/-- The time of the opening from a band of B ages before the turn. -/
def shortB (j : Stage p d) (B : ℕ) : ℕ :=
  j.s.Q*(266*highN j.s)+3*highN j.s+warmup j+Window.seekN j+roundM j (B+1000000000000*j.s.Q)

/-- **The opening from a band of ages.** The row was short of the turn by at most B ages. -/
theorem Clean.opening_turn (C : Clean j z a N) (A : armSites j z a N) (dry : j.rimClear z lo (date a N)) (l : lo+j.s.high < date a 0)
    (K : 4096 ≤ j.s.plan.K) (wide : 160000000000000000 ≤ j.s.Q) (R0 : 10000000000000000 ≤ j.s.plan.R) (old : 4*B ≤ j.s.U)
    (long : shortB j B+3*highN j.s ≤ N) (no : ∀ h ≤ N, ¬hot j z a h)
    (start : nearTurn j z a (33000000000000*j.s.Q) B (2*highN j.s)) :
    (∀ i, shortB j B ≤ i → i ≤ N → bare j z (date a i)) ∨
      (∃ i, highN j.s ≤ i ∧ i ≤ shortB j B ∧ Nineteen.settled j.r j.h z (date a (i+2*highN j.s))) ∨
      ∃ i, highN j.s ≤ i ∧ i ≤ shortB j B ∧ (∀ i', i ≤ i' → i' ≤ i+2*highN j.s → whole j z a i' ∧
        ∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k i'+1 < j.s.U) ∧ rowAge j z a (center j.s) i ≤ turnN j := by
  have H := highN_pos j
  have wu : warmup j = 50*highN j.s := rfl
  have hq := Nat.mul_le_mul_right (highN j.s) wide
  have hE : j.s.Q*(266*highN j.s) = 266*(j.s.Q*highN j.s) := by ring
  have size := period_big C.fund K R0
  have eT : turnN j = 34000000000000*j.s.Q := rfl
  unfold shortB at *
  obtain ⟨E,hE'⟩ : ∃ E, E = j.s.Q*(266*highN j.s) := ⟨_,rfl⟩
  have sk : Window.seekN j = 98000000000*(j.s.Q*highN j.s) := rfl
  have rm : 2819*highN j.s ≤ roundM j (B+1000000000000*j.s.Q) := by unfold roundM; omega
  have near : ∀ i, 2*highN j.s ≤ i → i ≤ E+3000*highN j.s+Window.seekN j → i ≤ N → ∀ k, claim j z k (date a i) →
      rowAge j z a k i ≤ turnN j ∨ j.s.U ≤ rowAge j z a k i+(B+1000000000000*j.s.Q) := fun i i1 i2 iN k on => by
    obtain ⟨x,hx,nx⟩ := C.loose.age_from (s := 2*highN j.s) le_rfl i i1 iN k on
    have dr : driftN j (2*highN j.s) i ≤ 500000000000*j.s.Q := by
      unfold driftN
      have := lag_count j (n := i-2*highN j.s) (q := 98000000266*j.s.Q+3000) (by
        have : (98000000266*j.s.Q+3000)*highN j.s = 98000000266*(j.s.Q*highN j.s)+3000*highN j.s := by ring
        omega)
      omega
    have lt := age_top j z a k i
    rcases hx with rfl|⟨k',on',rfl⟩
    · obtain h|h := turn_out (r := 0) (B := 0) (s := driftN j (2*highN j.s) i) (by omega)
        ((nx.trans (turn_mid (x := 0) (r := 0) (B := 0) (by omega) (.inl le_rfl) (by omega))).mono (by omega)) lt <;> omega
    · have x1 := age_top j z a k' (2*highN j.s)
      obtain h|h := turn_out (r := 33000000000000*j.s.Q) (B := B) (s := driftN j (2*highN j.s) i) (by omega)
        ((nx.trans (turn_mid (by omega) (start k' on') x1)).mono (by omega)) lt <;> omega
  -- the window from one upper dwell on
  obtain ⟨M,hM⟩ : ∃ M, N = highN j.s+(warmup j+M) := ⟨N-highN j.s-warmup j,by omega⟩
  have W : Window j z (a+highN j.s) (warmup j+M) := (C.dry (m := highN j.s) (n := warmup j+M) le_rfl hM.ge fun i _ y => no i (by omega)).window
  have R := C.rowsites
  have R' : Rowsites j z (a+highN j.s) (warmup j+M) := fun k k0 kQ => by
    have P := (C.part (m := highN j.s) (n := warmup j+M) hM.ge).rowsites
    exact P k k0 kQ
  have A' : armSites j z (a+highN j.s) (warmup j+M) := by
    have := A.shift (r := highN j.s) (by omega)
    rwa [show N-highN j.s = warmup j+M by omega] at this
  have eN : date (a+highN j.s) (warmup j+M) = date a N := by rw [SteadyBirth.date_shift,hM]
  have T : Thaws j z (a+highN j.s) (warmup j+M) := thaws_of (lo := lo) (by rw [eN]; exact dry) (l.trans_le (by
    rw [SteadyBirth.date_shift]; exact date_le.mpr (by omega)))
  -- a long whole stretch, or bare
  obtain ⟨M',hM'⟩ : ∃ M', N = (E+2*highN j.s)+(warmup j+M') := ⟨N-(E+2*highN j.s)-warmup j,by omega⟩
  obtain ⟨q,q1,q2,q3,h⟩ := (C.dry (m := E+2*highN j.s) (n := warmup j+M') (by omega) hM'.ge fun i _ y => no i (by omega)).window.long_or_bare
    wide (S := 2821*highN j.s) (by omega) (by omega)
  rcases h with wh|br
  swap
  · refine .inl fun i x y => ?_
    obtain ⟨i,rfl⟩ : ∃ r, i = E+2*highN j.s+r := ⟨i-(E+2*highN j.s),by omega⟩
    rw [← SteadyBirth.date_shift]
    exact br i (by omega) (by omega)
  have two := two_le j
  have ec : center j.s = ((j.s.Q/2:ℕ):ℤ) := by unfold center; omega
  have wh0 : ∀ i, E+2*highN j.s+q ≤ i → i ≤ E+2*highN j.s+q+2821*highN j.s → whole j z a i := fun i x y => by
    obtain ⟨r,rfl⟩ : ∃ r, i = E+2*highN j.s+r := ⟨i-(E+2*highN j.s),by omega⟩
    exact whole_shift.mp (wh r (by omega) (by omega))
  have wh' : ∀ i, E+highN j.s+q ≤ i → i ≤ E+highN j.s+q+2819*highN j.s → whole j z (a+highN j.s) i := fun i x y =>
    whole_shift.mpr (wh0 _ (by omega) (by omega))
  have cl {k : ℤ} (k0 : 0 ≤ k) (kQ : k < j.s.Q) := (wh0 (E+2*highN j.s+q+2819*highN j.s) (by omega) (by omega)).claims k0 kQ
  -- the ages at the end of the whole stretch
  by_cases all : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k (E+2*highN j.s+q+2819*highN j.s) ≤ turnN j
  · refine .inr (.inr ⟨E+2*highN j.s+q+2819*highN j.s,by omega,by omega,fun i' x y => ⟨wh0 i' (by omega) (by omega),fun k k0 kQ => ?_⟩,
      all _ (by omega) (by omega)⟩)
    have pos := (period_size C.fund K).1
    have rat := ratio j.s
    obtain ⟨r,rfl⟩ : ∃ r, i' = highN j.s+r := ⟨i'-highN j.s,by omega⟩
    have wr : ∀ i, E+highN j.s+q ≤ i → i ≤ r → whole j z (a+highN j.s) i := fun i x _ => whole_shift.mpr (wh0 _ (by omega) (by omega))
    have g := W.slow_by (m := E+highN j.s+q+2819*highN j.s) (n := r) (r := 3) (ext_site (R' k k0 kQ)) (by omega) k0 kQ (by omega) (by omega)
      (fun i' x _ => whole.claims (wr i' (by omega) (by omega)) k0 kQ)
      (fun i' x _ => T (E+highN j.s+q) i' (by omega) (by omega) (fun q' x' _ => wr q' x' (by omega)) k k0 kQ) (by omega)
    have a1 := all k k0 kQ
    unfold rowAge at g a1 ⊢
    rw [SteadyBirth.date_shift,SteadyBirth.date_shift,show highN j.s+(E+highN j.s+q+2819*highN j.s) = E+2*highN j.s+q+2819*highN j.s by omega] at g
    omega
  push Not at all
  obtain ⟨k,k0,kQ,big⟩ := all
  have high := (near (E+2*highN j.s+q+2819*highN j.s) (by omega) (by omega) (by omega) _ (cl k0 kQ)).resolve_left (by omega)
  have cf := compute_half C.fund
  have eA : rowAge j z (a+highN j.s) k (E+highN j.s+q+2819*highN j.s) = rowAge j z a k (E+2*highN j.s+q+2819*highN j.s) := by
    unfold rowAge
    rw [SteadyBirth.date_shift,show highN j.s+(E+highN j.s+q+2819*highN j.s) = E+2*highN j.s+q+2819*highN j.s by omega]
  rcases W.round_far T A' (fun x => ext_site (R' _ (exit_span (by omega) x).1 (exit_span (by omega) x).2.1)) wide (w₀ := E+highN j.s+q) (M := B+1000000000000*j.s.Q) (by omega) (by omega)
    (by omega) (by omega) (k := k) k0 kQ (by rw [eA]; exact high) wh' (by omega) with
    ⟨i,i1,i2,y,wi⟩|br
  · right; left
    have F := W.young_settled T R' (w₀ := i-2819*highN j.s) (i := i) (by omega) (by omega) (by omega) (fun i' x x' => wi i' (by omega) x') y (by omega)
    refine ⟨highN j.s+i,by omega,by omega,?_⟩
    rw [SteadyBirth.date_shift,← add_assoc] at F
    exact F
  · refine .inl fun i x y => ?_
    obtain ⟨i,rfl⟩ : ∃ r, i = highN j.s+r := ⟨i-highN j.s,by omega⟩
    rw [← SteadyBirth.date_shift]
    exact br i (by omega) (by omega)

/-- The time from a band to the end of the next period. -/
def swiftB (j : Stage p d) (B : ℕ) : ℕ := shortB j B+ripeN j+highN j.s

end any

variable (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {z : ℤ} {lo : Time} {a N M m B : ℕ}

/-- **An untouched base with claims near the turn is bare from `fallN` dates after M on**, if the period of the new row is over by M. -/
theorem Clean.gone_turn (C : Clean j z a N) (A : armSites j z a N) (K : 4096 ≤ j.s.plan.K) (wide : 160000000000000000 ≤ j.s.Q)
    (big : 200000000000000*j.s.Q ≤ j.s.U) (LO : openLoose j) (R0 : 10000000000000000 ≤ j.s.plan.R) (old : 4*B ≤ j.s.U)
    (clear : j.clearBand z lo (splitEnd j.s (date a N))) (l : lo+56000001*j.s.high ≤ date a 0)
    (rh : ripeN j ≤ highN j.s.next) (no : ∀ h ≤ N, ¬hot j z a h) (long : swiftB j B ≤ M) (MN : M ≤ N)
    (start : nearTurn j z a (33000000000000*j.s.Q) B (2*highN j.s))
    (vis : ∀ t, date a M ≤ t → t ≤ splitEnd j.s (date a M) → Visible g j z t)
    (un : ∀ t, date a M ≤ t → t ≤ splitEnd j.s (date a M) → ¬standing j.r j.h z t) :
    ∀ n, M+fallN j ≤ n → n+warmup j ≤ N → bare j z (date a n) := by
  intro n n1 n2
  have H := highN_pos j
  have h0 : 0 < j.s.high := by rw [← high_cast]; exact_mod_cast H
  have H1 : lo+j.s.high < date a 0 := by
    refine lt_of_lt_of_le ?_ l
    exact add_lt_add_right (by simpa using (mul_lt_mul_of_pos_right (by norm_num : (1:Time) < 56000001) h0)) lo
  have dry : j.rimClear z lo (date a N) := j.outer_rim (clearBand_mono clear le_rfl (FinishSpan.end_later j.s (date a N)))
  have rp : 2819*highN j.s ≤ ripeN j := by unfold ripeN; omega
  unfold swiftB at long
  rcases C.opening_turn A dry H1 K wide R0 old (by omega) no start with br|⟨m,m3,mo,low⟩|⟨m,m3,mo,wh,age⟩
  · exact br n (by omega) (by omega)
  · obtain ⟨m',i,_,m3',iM,low',s,paid,gone⟩ := chain_ends g C A clear l MN rh vis un M m (by omega) m3 (by omega) low (.inl (by omega))
    exact C.gone_after g A wide big clear l (fun h _ => no h) m3' iM low' s paid gone n n1 n2
  · exact C.gone_loose g A wide big LO clear l rh (fun h _ => no h) m3 (by omega) MN wh age vis un n n1 n2

end
end Gacs.Paper.SteadyBirth
