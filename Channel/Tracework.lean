module

public import Channel.Sweep
public import Channel.Step
public import Channel.Walk
public import Channel.Capcolor

/-! §21.4. **The lower level below a zone of upper bodies**, as an instance of `Cordon.Trace`. The only hypothesis about colors is `link`:
the row captured for a present upper body near c had the color of the zone. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open Gacs.Paper.Frontier.WorkBand Stage.Ballot
open scoped Classical ENNReal
open Gacs.Paper.SelfOrg
noncomputable section

variable (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {c R : ℤ} {S E : Time} {s : Strong.Word 1}

/-- The present upper bodies. -/
def onUp {p : Design} {d : ℝ} (j : Stage p d) (z : ℤ) (t : Time) : Prop := j.U.L.present (decoded j.r j.h z t)

/-- No damage at the lower level near c, from four upper periods before S to two after E. -/
def ground0 {p : Design} {d : ℝ} (j : Stage p d) (c R : ℤ) (S E : Time) : Prop :=
  ∀ y, |y-c| ≤ R → ∀ r : Time, S ≤ r+4*j.s.next.high → r ≤ E+2*j.s.next.high → j.h y r ∉ j.L.L.bad

theorem red_color {p : Design} {d : ℝ} {j : Stage p d} {y : ℤ} {t : Time} : red j s y t ↔ j.present y t ∧ colorAt j y t ≠ s 0 := by
  have key : (j.pigment y t = s) ↔ colorAt j y t = s 0 := by
    constructor
    · intro h; rw [← h]; exact (p.color j.n _).symm
    · intro h; funext i; rw [Subsingleton.elim i 0,← h]; exact p.color j.n _
  constructor
  · rintro ⟨e,seen,ne⟩
    obtain ⟨here,eq⟩ := j.display.mp seen
    exact ⟨here,fun h => ne (by rw [← eq]; exact key.mpr h)⟩
  · rintro ⟨here,ne⟩
    exact ⟨_,j.display.mpr ⟨here,rfl⟩,fun h => ne (key.mp h)⟩

theorem ground0.sound {t : Time} {z : ℤ} (G : ground0 j c R S E) (loc : |z-c|+6*(j.s.next.B:ℤ) ≤ R) (St : S ≤ t) (tE : t+2*j.s.next.high ≤ E) :
    sound j z t := fun w w1 w2 r r1 r2 => G w (by
      have := abs_le.mp (show |z-c| ≤ R-6*(j.s.next.B:ℤ) by linarith)
      have := (wide_body j).2.1
      have := (wide_body j).1
      rw [abs_le]; constructor <;> omega) r (St.trans r1) (r2.trans (by
        calc t+4*j.s.next.high = (t+2*j.s.next.high)+2*j.s.next.high := by ring
          _ ≤ _ := add_le_add tE le_rfl))

/-- **The trace structure.** -/
theorem tracework (fill : replenish (shown (Assembly.receiver.design g).orbit) j.w j.n) (go : move (shown (Assembly.receiver.design g).orbit) j.w j.n)
    (G : ground0 j c (R+6*(j.s.next.B:ℤ)) S E) (big : 500*(j.s.next.B:ℤ) ≤ R) (warm : 5*j.s.next.high ≤ S)
    (hurt : unhurt j c (491*(j.s.next.B:ℤ)) S E)
    (start : ∀ y, |y-c| + 9*(j.M.B:ℤ) ≤ 491*(j.s.next.B:ℤ) → control (shown (Assembly.receiver.design g).orbit) j.w j.n y S)
    (apart : ∀ y z t, onUp j y t → onUp j z t → y ≠ z → (j.s.next.B:ℤ) ≤ |y-z|)
    (link : ∀ z (t : Time) (u : ℕ), |z-c| ≤ 491*(j.s.next.B:ℤ) → t ∈ Set.Icc S E → onUp j z t → captures j.r j.h z (u:Time) →
      decoded j.r j.h z t = Nineteen.content j.r.tracks (Nineteen.block j.s j.L j.h z (u:Time)) →
      ∀ i < j.s.Q, (stateRow j.r j.h z (u:Time) i).color = s 0) :
    Cordon.Trace (j.s.next.B:ℤ) (j.M.B:ℤ) (readSlice (Assembly.receiver.design g).base.plan j.n+28*j.M.P.upper) (readSlice (Assembly.receiver.design g).base.plan j.n)
      j.s.next.high (j.s.next.low/8) S E c R (onUp j) (red j s) := by
  have wb := wide_body j
  have MB : (j.M.B:ℤ) = j.s.B := rfl
  have up : j.M.P.upper = j.s.high := rfl
  obtain ⟨s₁,s₂⟩ := short_clear g j
  have H := highN_pos j
  have rs : readSlice (Assembly.receiver.design g).base.plan j.n = j.s.high/6 := rfl
  have look := short_look g j
  have rat : j.s.next.low ≤ j.s.next.high := by
    rw [← low_cast,← high_cast]; exact_mod_cast low_high j.s.next
  have h0 : 0 < j.s.high := by rw [← high_cast]; exact_mod_cast H
  have mm : j.s.high/6+28*j.s.high ≤ 29*j.s.high := by
    rw [show (29:Time)*j.s.high = j.s.high+28*j.s.high by ring]
    exact add_le_add (div_le_self zero_le (by norm_num)) le_rfl
  have lt3 : 3000*j.s.high ≤ j.s.next.high := by
    rw [← high_cast,← high_cast]; exact_mod_cast (by omega : 3000*highN j.s ≤ highN j.s.next)
  have outer : ∀ z y t, |y-c| ≤ 490*(j.s.next.B:ℤ) → (∀ r ∈ Set.Icc t (t+j.s.next.low/8), onUp j z r) → red j s y t → t ∈ Set.Icc S E →
      y < z ∨ z+(j.s.next.B:ℤ) ≤ y := by
    intro z y t loc on hr ht
    by_contra! no
    obtain ⟨here,ne⟩ := red_color.mp hr
    have loc' := abs_le.mp loc
    have lt8 : (Nineteen.lookback j.s:Time) ≤ j.s.next.low/8 := by
      rw [le_div_iff₀ (by norm_num),mul_comm]
      exact (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans look.2
    have q0 : still j z t := fun w w1 w2 r r1 r2 => G w (by rw [abs_le]; constructor <;> omega) r (ht.1.trans r1)
      (r2.trans (add_le_add ht.2 (le_mul_of_one_le_left zero_le (by norm_num))))
    obtain ⟨u,cap,word,i,iQ,same⟩ := capture_color g q0 (warm.trans ht.1) (fun r r1 r2 => on r ⟨r1,r2.trans (add_le_add le_rfl lt8)⟩) here no.1 no.2
    exact ne (same.trans (link z t u (by rw [abs_le]; constructor <;> omega) ht (on t ⟨le_rfl,le_self_add⟩) cap word i iQ))
  refine {
    small := by rw [MB]; omega
    body := by rw [MB]; omega
    lag := ?_
    both := ?_
    unit := by rw [rs]; positivity
    brief := le_self_add
    step := ?_
    out := outer
    sweep := ?_ }
  · rw [rs,up]
    calc 2*(j.s.high/6+28*j.s.high) ≤ 2*(29*j.s.high) := by gcongr
      _ = 58*j.s.high := by ring
      _ ≤ 3000*j.s.high := by gcongr; norm_num
      _ ≤ _ := lt3
  · rw [rs,up]
    have a1 : (j.s.high/6+28*j.s.high)*2 ≤ j.s.next.high := by
      calc _ ≤ (29*j.s.high)*2 := by gcongr
        _ = 58*j.s.high := by ring
        _ ≤ 3000*j.s.high := by gcongr; norm_num
        _ ≤ _ := lt3
    rw [← NNReal.coe_le_coe] at a1 rat ⊢
    push_cast at a1 rat ⊢
    have := NNReal.coe_nonneg j.s.next.high
    linarith
  · intro y t hr l tE loc
    have w1 : j.M.P.upper ≤ S := by
      rw [up]
      exact ((le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 3000)).trans lt3).trans
        ((le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 5)).trans warm)
    exact Stage.back fill go hurt w1 start (by rw [MB]; omega) ((add_le_add le_rfl le_self_add).trans l) tE hr
  · intro e r t loc er short St tE one two
    have ne : e ≠ r := er.ne
    have T0 : t ∈ Set.Icc t (t+3*j.s.next.high+j.s.next.low/8) := ⟨le_rfl,le_self_add.trans le_self_add⟩
    have ap := apart e r t (one t T0) (two t T0) ne
    have ab : |e-r| = r-e := by rw [abs_sub_comm]; exact abs_of_pos (by omega)
    rw [ab] at ap
    have loc' := abs_le.mp loc
    have t2 : t+2*j.s.next.high ≤ E := (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) zero_le)).trans tE
    have le' : |e-c|+6*(j.s.next.B:ℤ) ≤ R+6*(j.s.next.B:ℤ) := by linarith
    have de : sound j e t := G.sound g le' St t2
    have lr : |r-c|+6*(j.s.next.B:ℤ) ≤ R+6*(j.s.next.B:ℤ) := by
      have : |r-c| ≤ R := by rw [abs_le]; constructor <;> omega
      linarith
    have dr : sound j r t := G.sound g lr St t2
    obtain ⟨u,v,tu,uv,vt,clean⟩ := swept g de dr (warm.trans St) (by omega) (by omega) (fun q l h => one q ⟨l,h⟩) (fun q l h => two q ⟨l,h⟩)
    have mf : j.s.high/6+28*j.s.high ≤ fillT j := by
      refine mm.trans ?_
      have e1 : (29:Time)*j.s.high = ((29*highN j.s:ℕ):Time) := by rw [← high_cast]; push_cast; rfl
      rw [e1]
      exact Nat.cast_le.mpr (by omega)
    refine ⟨v,⟨?_,vt⟩,fun y q hq vq hr inside => ?_⟩
    · rw [rs,up]; exact (add_le_add tu mf).trans uv
    have uq : u ≤ q := by
      rw [rs,up] at vq
      exact le_of_add_le_add_right (uv.trans (vq.trans (add_le_add le_rfl mf)))
    have qE : q ∈ Set.Icc S E := ⟨St.trans hq.1,hq.2.trans (vt.trans tE)⟩
    have keep {z : ℤ} (o : ∀ q ∈ Set.Icc t (t+3*j.s.next.high+j.s.next.low/8), onUp j z q) : ∀ r ∈ Set.Icc q (q+j.s.next.low/8), onUp j z r :=
      fun r h => o r ⟨hq.1.trans h.1,h.2.trans (add_le_add (hq.2.trans vt) le_rfl)⟩
    obtain ⟨here,ne'⟩ := red_color.mp hr
    have o1 := outer e y q (by rw [abs_le]; constructor <;> omega) (keep one) hr qE
    obtain ⟨y',here',place,same⟩ := clean q uq hq.2 y here (by omega) inside.2
    have hr' : red j s y' q := red_color.mpr ⟨here',by rwa [← same]⟩
    rcases place with p|p
    · have := outer e y' q (by rw [abs_le]; constructor <;> omega) (keep one) hr' qE
      omega
    · have := outer r y' q (by rw [abs_le]; constructor <;> omega) (keep two) hr' qE
      omega

#print axioms tracework

end
end Gacs.Paper.SteadyBirth
