module

public import Channel.Zone
public import Gacs.Paper.S11.StartupLocal

/-! §21.4, Lemma 21.8 in the repaired form. **One color comes down one level** after a wait of 170 upper periods. The hypothesis `paint`
says that a captured row has the color of its upper letter. The hypothesis `ent` is the arrival of the arms, `Attribution.entry`. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open Gacs.Paper.Frontier.WorkBand Stage.Ballot
open scoped Classical ENNReal
open Gacs.Paper.SelfOrg
noncomputable section

variable (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {x : ℤ} {a : ℕ} {s : Strong.Word 1}

/-- The upper period, as a number of the layout. -/
abbrev upN (j : Stage (Assembly.receiver.design g) g.val) : ℕ := upper (Assembly.receiver.design g).base.plan.R (j.n+1)
/-- The upper body, as a number of the layout. -/
abbrev upW (j : Stage (Assembly.receiver.design g) g.val) : ℕ := B (Assembly.receiver.design g).base.plan.R (j.n+1)

theorem descend (up : reliable (Assembly.receiver.design g).orbit j.trial (j.n+1) j.w)
    (fill' : replenish (shown (Assembly.receiver.design g).orbit) j.w (j.n+1))
    (fill : replenish (shown (Assembly.receiver.design g).orbit) j.w j.n) (go : move (shown (Assembly.receiver.design g).orbit) j.w j.n)
    (keep : SelfOrg.lasts (shown (Assembly.receiver.design g).orbit) j.w s (j.n+1))
    (ent : ∀ y, SelfOrg.downward j.w j.n y a → SelfOrg.controlledUp (Assembly.receiver.design g).orbit j.w j.n y a →
      SelfOrg.control (shown (Assembly.receiver.design g).orbit) j.w j.n y (SelfOrg.due (Assembly.receiver.design g).base.plan j.n a))
    (paint : ∀ z (t : Time) (u : ℕ), onUp j z t → captures j.r j.h z (u:Time) →
      decoded j.r j.h z t = Nineteen.content j.r.tracks (Nineteen.block j.s j.L j.h z (u:Time)) →
      ∀ d, SelfOrg.see (shown (Assembly.receiver.design g).orbit) (j.n+1) j.w z t = some d →
      ∀ i < j.s.Q, (stateRow j.r j.h z (u:Time) i).color = d.color 0)
    (warm : 5*(upN g j) ≤ a)
    (dry : SelfOrg.quiet j.w j.n x (a+170*(upN g j)+6*(upN g j)) (5400*((upW g j):ℤ)) (220*(upN g j)))
    (top : ∀ y, 2*|y-x| ≤ 5400*((upW g j):ℤ) → SelfOrg.blue (shown (Assembly.receiver.design g).orbit) j.w s (j.n+1) a y) :
    SelfOrg.blue (shown (Assembly.receiver.design g).orbit) j.w s j.n (a+170*(upN g j) : ℕ) x := by
  let p := Assembly.receiver.design g
  let A := above j up
  have WB := wide_body j
  have W0 : ((upW g j):ℤ) = (j.s.next.B:ℤ) := rfl
  have B0 : (B p.base.plan.R j.n:ℤ) = (j.s.B:ℤ) := rfl
  have H0 : ((upN g j):Time) = j.s.next.high := rfl
  have L0 : (upper p.base.plan.R j.n:Time) = j.s.high := rfl
  have u0 : (0:ℝ) < (upN g j) := by exact_mod_cast (scales_pos p.base.plan.large (j.n+1)).2.2
  have small : 23*(upper p.base.plan.R j.n:ℝ) ≤ (upN g j) := (step p.base.plan.large j.n).bigH
  have big : 23*(j.s.B:ℤ) ≤ j.s.next.B := by exact_mod_cast (step p.base.plan.large j.n).bigW
  have l0 : (0:ℝ) ≤ upper p.base.plan.R j.n := Nat.cast_nonneg _
  have warm' : 5*((upN g j):ℝ) ≤ a := by exact_mod_cast warm
  -- no damage nearby at the two levels
  have clear : ∀ y, |y-x| ≤ 2700*(j.s.next.B:ℤ) → ∀ r : Time, (r:ℝ) ≤ a+176*(upN g j) → (a:ℝ) < r+44*(upN g j) →
      Ten.point y r ∉ scars p.base j.n j.w := by
    intro y loc r hi lo
    refine dry y (by rw [W0]; omega) r ?_ ?_
    · rw [← NNReal.coe_le_coe]; push_cast; linarith
    · rw [← NNReal.coe_lt_coe]; push_cast; linarith
  have clear' : ∀ y, |y-x| ≤ 2700*(j.s.next.B:ℤ) → ∀ r : Time, (r:ℝ) ≤ a+176*(upN g j) → (a:ℝ) < r+44*(upN g j) →
      Ten.point y r ∉ scars p.base (j.n+1) j.w :=
    fun y loc r hi lo bad => clear y loc r hi lo (Gacs.Paper.Ten.boot_sub _ _ _ bad)
  have ground : ∀ y, |y-x| ≤ 2700*(j.s.next.B:ℤ) → ∀ r : Time, (r:ℝ) ≤ a+176*(upN g j) → (a:ℝ) < r+44*(upN g j) → j.h y r ∉ j.L.L.bad := by
    intro y loc r hi lo bad
    apply clear y loc r hi lo
    rw [← j.ok.1.2]
    exact (Ten.damage_iff _ _ y r).mpr bad
  have upperControl : ∀ y, |y-x| ≤ 2700*(j.s.next.B:ℤ) → SelfOrg.control (shown p.orbit) j.w (j.n+1) y a :=
    fun y loc => controlled _ _ _ _ (top y (by rw [W0]; omega))
  -- the lower level is controlled one upper period later, and stays so
  have hurt (S E : Time) (lo : (a:ℝ)+(upN g j) ≤ S) (hi : (E:ℝ) ≤ a+170*(upN g j)) : unhurt j x (491*(j.s.next.B:ℤ)) S E := by
    intro y loc r rE Sr
    change r ≤ E+3*(upper p.base.plan.R j.n:Time) at rE
    change S < r+34*(upper p.base.plan.R j.n:Time) at Sr
    rw [← NNReal.coe_le_coe] at rE
    rw [← NNReal.coe_lt_coe] at Sr
    push_cast at rE Sr
    exact clear y (by omega) r (by linarith) (by linarith)
  have first : ∀ y, |y-x|+9*(j.M.B:ℤ) ≤ 491*(j.s.next.B:ℤ) →
      SelfOrg.control (shown p.orbit) j.w j.n y ((a+(upN g j):ℕ):Time) := by
    intro y loc
    have MB : (j.M.B:ℤ) = j.s.B := rfl
    refine ent y ?_ ?_
    · intro z near r hi lo
      unfold trickleReach at near
      rw [W0,B0] at near
      have := abs_sub_le z y x
      unfold SelfOrg.due at hi lo
      rw [← NNReal.coe_le_coe] at hi
      rw [← NNReal.coe_lt_coe] at lo
      push_cast [Twelve.span₀] at hi lo
      exact clear z (by omega) r (by linarith) (by linarith)
    · intro z near
      unfold downArea trickleReach at near
      rw [W0,B0] at near
      have := abs_sub_le z y x
      exact upperControl z (by omega)
  have later : ∀ y, |y-x|+9*(j.M.B:ℤ) ≤ 491*(j.s.next.B:ℤ) → ∀ t : Time, (a:ℝ)+(upN g j) ≤ t → (t:ℝ) ≤ a+170*(upN g j) →
      SelfOrg.control (shown p.orbit) j.w j.n y t := by
    intro y loc t lo hi
    exact Gacs.Paper.Frontier.Stage.held fill (hurt ((a+(upN g j):ℕ):Time) t (by push_cast; exact le_rfl) hi) first loc
      (by rw [← NNReal.coe_le_coe]; push_cast; exact lo) le_rfl
  -- the upper letters keep the color
  have above_blue : ∀ z (t : Time) d, |z-x| ≤ 502*(j.s.next.B:ℤ) → (a:ℝ)+2*(upN g j) ≤ t → (t:ℝ) ≤ a+171*(upN g j) →
      SelfOrg.see (shown p.orbit) (j.n+1) j.w z t = some d → d.color = s := by
    intro z t d loc lo hi seen
    have tT : (t:ℝ) ≤ (⌈t⌉₊:ℝ) := by exact_mod_cast Nat.le_ceil t
    have Tt : (⌈t⌉₊:ℝ) < t+1 := by exact_mod_cast Nat.ceil_lt_add_one (zero_le (a := t))
    have T1 : ⌈t⌉₊ ≤ a+171*(upN g j) := Nat.ceil_le.mpr (by rw [← NNReal.coe_le_coe]; push_cast; exact hi)
    have aT : a < ⌈t⌉₊ := by
      have : (a:ℝ) < (⌈t⌉₊:ℝ) := by linarith
      exact_mod_cast this
    generalize ⌈t⌉₊ = T at tT Tt T1 aT
    have un : 0 < (upN g j) := by exact_mod_cast u0
    have e₁ := Nat.div_add_mod (T-a-1) (upN g j)
    have e₂ := Nat.mod_lt (T-a-1) un
    have h170 : (T-a-1)/(upN g j)+1 ≤ 171 := by
      have : (T-a-1)/(upN g j) < 171 := (Nat.div_lt_iff_lt_mul un).mpr (by omega)
      omega
    generalize hk : (T-a-1)/(upN g j) = k at e₁ h170
    have k1 : T ≤ a+(k+1)*(upN g j) := by rw [add_mul,one_mul,mul_comm k]; omega
    have k2 : a+k*(upN g j) < T := by rw [mul_comm k]; omega
    have k2' : (a:ℝ)+k*(upN g j) < T := by exact_mod_cast k2
    have T1' : (T:ℝ) ≤ a+171*(upN g j) := by exact_mod_cast T1
    have hr : SelfOrg.reach (Assembly.receiver.design g).base.plan (j.n+1) (k+1) ≤ 2100*(j.s.next.B:ℤ) := by
      unfold SelfOrg.reach
      change (12*((k+1:ℕ):ℤ)+9)*(j.s.next.B:ℤ) ≤ _
      exact mul_le_mul_of_nonneg_right (by push_cast; omega) (by omega)
    have blueT := keep z a T (k+1) (Or.inr (show (upN g j) ≤ a by omega)) aT k1 (by
        intro y near r rhi rlo
        rw [← NNReal.coe_le_coe] at rhi
        rw [← NNReal.coe_lt_coe] at rlo
        push_cast [Twelve.span₀] at rhi rlo
        have := abs_sub_le y z x
        have near' : |y-z| ≤ SelfOrg.reach (Assembly.receiver.design g).base.plan (j.n+1) (k+1) := by omega
        have near₂ := near'.trans hr
        exact clear' y (by omega) r (by linarith) (by nlinarith)) (by
        intro y near
        have := abs_sub_le y z x
        have near₂ := near.trans hr
        exact top y (by rw [W0]; omega))
    refine blueT.2.2 z t d (by change |z-z| < _; rw [sub_self,abs_zero,W0]; omega) ⟨?_,?_⟩ seen
    · rw [← NNReal.coe_le_coe]; push_cast; exact tT
    · rw [← NNReal.coe_lt_coe]; push_cast [Twelve.span₀]
      have : (1:ℝ) ≤ (upN g j) := by exact_mod_cast un
      linarith
  -- two upper letters have one color
  have one : inked A x (502*(j.s.next.B:ℤ)) ((a:Time)+2*j.s.next.high) ((a:Time)+171*((upN g j):Time)) := by
    have shade : ∀ z (t : Time), |z-x| ≤ 502*(j.s.next.B:ℤ) → t ∈ Set.Icc ((a:Time)+2*j.s.next.high) ((a:Time)+171*((upN g j):Time)) →
        A.present z t → (A.data z t).core.val.color = s 0 := by
      intro z t loc time on
      have t1 := NNReal.coe_le_coe.mpr time.1
      have t2 := NNReal.coe_le_coe.mpr time.2
      rw [← H0] at t1
      push_cast at t1 t2
      have c := above_blue z t _ loc t1 t2 (A.display.mpr ⟨on,rfl⟩)
      rw [← c]
      exact (p.color A.n _).symm
    exact fun y z ly lz r hr oy oz => (shade y r ly hr oy).trans (shade z r lz hr oz).symm
  -- the end
  have fin := later x (by rw [sub_self,abs_zero]; change 0+9*(j.s.B:ℤ) ≤ _; omega) ((a+170*(upN g j):ℕ):Time)
    (by push_cast; linarith) (by push_cast; exact le_rfl)
  refine ⟨fin.1,by obtain ⟨r,rec,y,d,ac,seen⟩ := fin.2; exact ⟨y,r,d,ac,rec,seen⟩,fun y r d ac rec seen => ?_⟩
  by_contra ne
  have r1 : (r:ℝ) ≤ a+170*(upN g j) := by have := NNReal.coe_le_coe.mpr rec.1; push_cast at this; exact this
  have r2 : (a:ℝ)+168*(upN g j) ≤ r := by
    have := NNReal.coe_lt_coe.mpr rec.2
    push_cast [Twelve.span₀] at this
    linarith
  have wide : 500*(j.s.next.B:ℤ) ≤ 509*(j.s.next.B:ℤ) := by omega
  refine zone_clean g (c := x) (a := (a:Time)) (S := (a:Time)+32*((upN g j):Time)) (E := r) (F := (a:Time)+171*((upN g j):Time)) (s := s) up fill' fill go
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ y ?_ ⟨d,seen,ne⟩
  · intro z loc q qF aq
    change q ≤ (a:Time)+171*((upN g j):Time)+3*((upN g j):Time) at qF
    change (a:Time) < q+34*((upN g j):Time) at aq
    rw [← NNReal.coe_le_coe] at qF
    rw [← NNReal.coe_lt_coe] at aq
    push_cast at qF aq
    exact clear' z (by omega) q (by linarith) (by linarith)
  · rw [← H0]; exact_mod_cast warm
  · exact fun z loc => upperControl z (by omega)
  · exact one
  · intro z loc q Sq qE
    rw [← H0,← NNReal.coe_le_coe] at Sq qE
    push_cast at Sq qE
    exact ground z (by omega) q (by linarith) (by linarith)
  · exact hurt _ _ (by push_cast; linarith) r1
  · exact fun z loc => later z loc _ (by push_cast; linarith) (by push_cast; linarith)
  · rw [← H0]
  · rw [← H0,← NNReal.coe_le_coe]; push_cast; linarith
  · rw [← H0,← NNReal.coe_le_coe]; push_cast; linarith
  · rw [← H0,← NNReal.coe_le_coe]; push_cast; linarith
  · intro z t u loc time on cap word i iQ
    have seenUp : SelfOrg.see (shown p.orbit) (j.n+1) j.w z t = some _ := A.display.mpr ⟨on,rfl⟩
    have t1 := NNReal.coe_le_coe.mpr time.1
    have t2 := NNReal.coe_le_coe.mpr time.2
    push_cast at t1
    rw [paint z t u on cap word _ seenUp i iQ,above_blue z t _ (loc.trans (by omega)) (by linarith) (by linarith) seenUp]
  · have : |y-x| < (j.s.B:ℤ) := ac
    omega

#print axioms descend
end
end Gacs.Paper.SteadyBirth
