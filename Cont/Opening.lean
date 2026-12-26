module

public import Cont.Youngrow
public import Cont.Strip
public import Cont.Ripens

/-! **The opening of a clean strip.** Within `openN` dates a body is bare for the rest of the strip, or its row is settled and low, unless
a conversion takes place in the strip. Nothing is asked about the row at the start. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {a N m n : ℕ} {lo : Time}

/-- The pitches of a row in a clean rim. -/
theorem pitch_of_rim {b t : Time} (dry : j.rimClear z lo t) (l : lo+j.s.high < b) : j.pitchGuard z b t := fun _ kQ w hw =>
  dry _ (j.rim_self kQ) w (l.trans_le hw.1) hw.2

/-- **A whole row in a clean rim thaws.** -/
theorem thaws_of (dry : j.rimClear z lo (date a N)) (l : lo+j.s.high < date a 0) : Thaws j z a N := by
  intro m n mn nN wh k k0 kQ
  obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le k0
  have H1 : 0 < j.s.high := by rw [← high_cast]; exact_mod_cast highN_pos j
  have start : lo ≤ date a m := le_self_add.trans (l.le.trans (date_le.mpr (Nat.zero_le _)))
  have all (t : Time) (ht : t ∈ Set.Icc (date a m) (date a n)) : Nineteen.cohort j.r j.h z t := by
    obtain ⟨i,mi,ie,_,s⟩ := grid_of (j := j) ht.1 ht.2
    exact cohort_congr s (wh i mi ie).cohort
  have late : date a m+2817*j.s.high < date a n := by
    refine lt_of_lt_of_le ?_ (date_le.mpr mn)
    rw [date_add]
    push_cast
    rw [high_cast,show (2818:Time)*j.s.high = 2817*j.s.high+j.s.high by ring,← add_assoc]
    exact lt_add_of_pos_right _ H1
  exact j.thawed_rim (fun x r v h q => dry x r v ((add_le_add_left start _).trans_lt h) (q.trans (date_le.mpr nN)))
    (fun k kQ w hw => pitch_of_rim dry l k kQ w ⟨(date_le.mpr (Nat.zero_le _)).trans hw.1,hw.2.trans (date_le.mpr nN)⟩) all late le_rfl
    (j.rim_self (k := k) (by omega)) (j.cohort_resident (all _ ⟨date_le.mpr (by omega),le_rfl⟩) (by omega))

/-- The time of the opening. -/
def openN (j : Stage p d) : ℕ := j.s.Q*(266*highN j.s)+3*highN j.s+warmup j+Window.seekN j+roundN j

theorem Clean.opening (C : Clean j z a N) (A : armSites j z a N) (dry : j.rimClear z lo (date a N)) (l : lo+j.s.high < date a 0)
    (wide : 160000000000000000 ≤ j.s.Q) (long : openN j+3*highN j.s ≤ N) (no : ∀ h ≤ N, ¬hot j z a h) :
    (∀ i, openN j ≤ i → i ≤ N → bare j z (date a i)) ∨
      ∃ i, highN j.s ≤ i ∧ i ≤ openN j ∧ Nineteen.settled j.r j.h z (date a (i+2*highN j.s)) := by
  have H := highN_pos j
  have wu : warmup j = 50*highN j.s := rfl
  have hq := Nat.mul_le_mul_right (highN j.s) wide
  have h43 : 43*highN j.s ≤ j.s.Q*(266*highN j.s) := by
    have : j.s.Q*(266*highN j.s) = 266*(j.s.Q*highN j.s) := by ring
    omega
  unfold openN at *
  obtain ⟨E,hE⟩ : ∃ E, E = j.s.Q*(266*highN j.s) := ⟨_,rfl⟩
  have sk : Window.seekN j = 98000000000*(j.s.Q*highN j.s) := rfl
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
    wide (S := 2819*highN j.s) (by omega) (by omega)
  rcases h with wh|br
  swap
  · refine .inl fun i x y => ?_
    obtain ⟨i,rfl⟩ : ∃ r, i = E+2*highN j.s+r := ⟨i-(E+2*highN j.s),by omega⟩
    rw [← SteadyBirth.date_shift]
    exact br i (by omega) (by omega)
  have two := two_le j
  have ec : center j.s = ((j.s.Q/2:ℕ):ℤ) := by unfold center; omega
  have wh' : ∀ i, E+highN j.s+q ≤ i → i ≤ E+highN j.s+q+2819*highN j.s → whole j z (a+highN j.s) i := fun i x y => by
    obtain ⟨r,rfl⟩ : ∃ r, i = E+highN j.s+r := ⟨i-(E+highN j.s),by omega⟩
    have := wh r (by omega) (by omega)
    rw [show a+(E+2*highN j.s) = a+highN j.s+(E+highN j.s) by ring] at this
    exact whole_shift.mp this
  rcases W.round T A' (fun x => ext_site (R' _ (exit_span (by omega) x).1 (exit_span (by omega) x).2.1)) wide (w₀ := E+highN j.s+q) (by omega) wh' (by omega) with
    ⟨i,i1,i2,y,wi⟩|br
  · right
    have F := W.young_settled T R' (w₀ := i-2819*highN j.s) (i := i) (by omega) (by omega) (by omega) (fun i' x x' => wi i' (by omega) x') y (by omega)
    refine ⟨highN j.s+i,by omega,by omega,?_⟩
    rw [SteadyBirth.date_shift,← add_assoc] at F
    exact F
  · refine .inl fun i x y => ?_
    obtain ⟨i,rfl⟩ : ∃ r, i = highN j.s+r := ⟨i-highN j.s,by omega⟩
    rw [← SteadyBirth.date_shift]
    exact br i (by omega) (by omega)

end
end Gacs.Paper.SteadyBirth
