module

public import Cont.Limbfill
public import Cont.Rightfill

/-! **The full arm of a right sender.** `right_fill` in the words of the chain, as `left_limb`.

WARNING: with `L`, as in `Leftland`: about a machine with the candidate rules R1-R3, not about the present one. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open Gacs.Paper.Frontier.WorkBand Stage.Ballot
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {o y z : ℤ} {a N m₀ n i q i₀ : ℕ} {lo hi : Time}

theorem limb_left (m : ℕ) : pt j (pt j o (-(j.s.Q:ℤ))) (pit j false m) = o-(m:ℤ)*j.s.B := by
  unfold pt
  simp only [pit,Bool.false_eq_true,ite_false]
  ring

/-- **A right sender makes a full young arm.** -/
theorem right_limb (L : Law j.s j.M) (cell : L.cell = j.cell) {pivot : ℕ} (b : Stretch j o lo hi pivot) (half : pivot = j.s.Q/2)
    (flags : ∀ t ∈ Set.Icc lo hi, ∀ i < j.s.Q, j.s.process < Ballot.ageAt j (Nineteen.place j.s o i) t →
      (j.cell (j.h (Nineteen.place j.s o i) t)).2.core.val.growing false = true)
    (dye : dyed j o lo hi)
    (R : landRight j o a N) (from₀ : lo+2818*j.s.high ≤ date a 0) (to₀ : date a N ≤ hi) (full : hi < date a (N+1))
    (wide : 160000000000000000 ≤ j.s.Q) (K : 4096 ≤ j.s.plan.K)
    (calm : bareN j ≤ m₀) (late : Ext.clearN j ≤ m₀) (fit : Ext.clearN j+warmup j ≤ N)
    (early : ∀ q, lo ≤ q → q ≤ date a (m₀+6*highN j.s+2) → heightAt j o (endIx j.s false) q ≤ growAt j.s)
    (empty : ∀ i, m₀ ≤ i → i ≤ N → ∀ z, o-2*((j.s.Q:ℤ)*j.s.B) < z → z ≤ o-(j.s.Q:ℤ)*j.s.B → bare j z (date a i))
    (still : ∀ y, o-((j.s.Q:ℤ)+1)*j.s.B < y → y < o → ∀ q, date a m₀ ≤ q → q ≤ date a N → Meek j y q)
    (west : Westcalm L o a m₀ N) :
    ∃ s n, m₀ < s ∧ s+2*highN j.s ≤ n ∧ n ≤ N ∧
      (∀ q, s ≤ q → q ≤ n → growAt j.s < heightAt j o (endIx j.s false) (date a q) ∧
        heightAt j o (endIx j.s false) (date a q) ≤ growAt j.s+growR j+4) ∧
      ∀ q, s ≤ q → q ≤ n → limbFull j (pt j o (-(j.s.Q:ℤ))) a false q := by
  obtain ⟨n,c,v,t,nN,mc,cv,vc,vt,tv,tn,cn,cTall,above,⟨i₀,i0,ic,off⟩,arm⟩ :=
    right_fill L cell b half flags dye R from₀ to₀ full wide K calm late fit early empty still west
  subst half
  have B0 : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have two := two_le j
  have q210 := (stages j.s).1
  have Q2 : (210:ℤ) ≤ j.s.Q := by exact_mod_cast q210
  have QB : 210*(j.s.B:ℤ) ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right Q2 B0.le
  have hN := highN_pos j
  have hc : ((highN j.s:ℕ):Time) = j.s.high := high_cast j.s
  have up : j.M.P.upper = j.s.high := rfl
  have zo : pt j o (-(j.s.Q:ℤ)) = o-(j.s.Q:ℤ)*j.s.B := by unfold pt; ring
  have e4 : ((j.s.Q:ℤ)+1)*j.s.B = (j.s.Q:ℤ)*j.s.B+j.s.B := by ring
  have lined := lined_of_strip b.strip (a := a) (r := 0) (N := N) from₀ to₀
  have st : ∀ i, i ≤ N → upright j o (date a i) := fun i iN k k0 kQ => (lined.1.row i (Nat.zero_le _) iN k k0 kQ).1
  have lo0 : lo ≤ date a 0 := le_self_add.trans from₀
  have d0 : ∀ i, date a 0 ≤ date a i := fun i => date_le.mpr (Nat.zero_le i)
  have clean : ∀ z, o-(j.s.Q:ℤ)*j.s.B < z → z < o+(j.s.Q:ℤ)*j.s.B → Clean j z a N := fun z l u =>
    R z (by linarith) (by linarith)
  have sites : ∀ y, o-((j.s.Q:ℤ)+1)*j.s.B < y → y < o → ∀ i : ℤ, |i| ≤ j.s.Q → Ext.Site j (pt j y i) a N := by
    intro y y0 y1 i hi'
    rw [e4] at y0
    have h := abs_le.mp hi'
    have h1 : i*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right h.2 B0.le
    have h2 : -(j.s.Q:ℤ)*j.s.B ≤ i*j.s.B := mul_le_mul_of_nonneg_right h.1 B0.le
    refine (R _ ?_ ?_).site0
    · unfold pt; linarith
    · unfold pt; linarith
  -- the first date of the full chain
  obtain ⟨s,hs⟩ : ∃ s, s = ⌊t⌋₊+1-a := ⟨_,rfl⟩
  have m0t : date a m₀ < t := mc.trans (cv.trans_le vt)
  have fl : a+m₀ ≤ ⌊t⌋₊ := Nat.le_floor m0t.le
  have ts : t ≤ date a s := by
    have h := (Nat.lt_floor_add_one t).le
    unfold date
    rw [show a+s = ⌊t⌋₊+1 by omega]
    exact_mod_cast h
  have st1 : date a s ≤ t+1 := by
    unfold date
    rw [show a+s = ⌊t⌋₊+1 by omega]
    push_cast
    gcongr
    exact Nat.floor_le zero_le
  have room : s+2*highN j.s ≤ n := by
    have pay := fill_paid (j := j) (W := pauseN j) le_rfl vc cn
    have H1 : (1:Time) ≤ j.s.high := by rw [← hc]; exact_mod_cast hN
    have key : date a (s+2*highN j.s) ≤ date a n := by
      refine le_trans ?_ pay
      rw [date_add]
      calc date a s+((2*highN j.s:ℕ):Time) ≤ (t+1)+((2*highN j.s:ℕ):Time) := by gcongr
        _ ≤ ((v+((j.s.Q+2:ℕ):Time)*pace j.M 1+(pauseN j:Time)+(pauseN j:Time))+j.s.high)+4*j.s.high := by
          rw [Nat.cast_mul,hc]
          gcongr
          · exact tv.trans le_self_add
          · norm_num
        _ = _ := by ring
    exact date_le.mp key
  have is : i₀ ≤ s := date_le.mp ((ic.trans (cv.le.trans vt)).trans ts)
  refine ⟨s,n,by omega,room,nN,fun q sq qn => above _ ((cv.le.trans vt).trans (ts.trans (date_le.mpr sq))) (date_le.mpr qn),fun q sq qn => ?_⟩
  have qN : q ≤ N := qn.trans nN
  have tq : t ≤ date a q := ts.trans (date_le.mpr sq)
  have A := arm (date a q) tq (date_le.mpr qn)
  have hq := (above (date a q) ((cv.le.trans vt).trans tq) (date_le.mpr qn)).1
  -- the root
  have ez' : pt j o (-(j.s.Q:ℤ)) = pt j o (sign false*j.s.Q) := by simp [sign]
  have r0 : limbAge j (pt j o (-(j.s.Q:ℤ))) a false 0 q = heightAt j o (endIx j.s false) (date a q) := by
    rw [← limb_ext,root_end ez',ageAt_left]
  have cl := lined.1.row q (Nat.zero_le _) qN 0 le_rfl (by omega)
  have p0 : pt j (pt j o (-(j.s.Q:ℤ))) (pit j false 0) = pt j o 0 := by rw [root_end ez']; unfold endOf; simp
  have rootOk : limbRoot j (pt j o (-(j.s.Q:ℤ))) a false q := by
    have pr := grow_process (R o (by linarith) (by linarith)).fund
    have fg := flags (date a q) ⟨lo0.trans (d0 q),(date_le.mpr qN).trans to₀⟩ 0 (by omega) (by
      change j.s.process < heightAt j o (endIx j.s false) (date a q); omega)
    have pl : Nineteen.place j.s o 0 = pt j o 0 := (left_place (j := j) (o := o)).symm.trans (by unfold pt; ring)
    rw [pl] at fg
    unfold limbRoot limb
    rw [p0]
    refine ⟨cl.1.1,?_,fg,cl.2.1,fun i e old => ?_⟩
    swap
    · obtain ⟨w,dw⟩ := dye
      have ri : limbAge j (pt j o (-(j.s.Q:ℤ))) a false 0 i = heightAt j o (endIx j.s false) (date a i) := by
        rw [← limb_ext,root_end ez',ageAt_left]
      have k1 := dw (date a q) ⟨lo0.trans (d0 q),(date_le.mpr qN).trans to₀⟩ 0 (by omega) hq
      have k2 := dw (date a i) ⟨lo0.trans (d0 i),(date_le.mpr (by omega)).trans to₀⟩ 0 (by omega) (by
        change growAt j.s < heightAt j o (endIx j.s false) (date a i); rw [← ri]; exact old)
      rw [pl] at k1 k2
      exact k1.trans k2.symm
    refine (show _ = (0:ℤ) from cl.1.2).trans ?_
    simp [pit,sign]
  have arms : ∀ m, 1 ≤ m → m ≤ j.s.Q → limbArm j (pt j o (-(j.s.Q:ℤ))) a false m q := by
    intro m m1 mQ
    have a1 := A (m-1) (by omega)
    rw [show m-1+1 = m by omega,← limb_left] at a1
    have h1 : (1:ℤ)*j.s.B ≤ (m:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast m1) B0.le
    have hQ : (m:ℤ)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast mQ) B0.le
    have pe := limb_left (j := j) (o := o) m
    refine ⟨a1.2.1,?_,?_⟩
    · have sq : (j.data (pt j (pt j o (-(j.s.Q:ℤ))) (pit j false m)) (date a q)).kind ≠ .growth true := by
        rw [a1.2.1]; exact fun h => Kind.noConfusion h (fun h => Bool.noConfusion h)
      rcases Ext.kinds_left sites clean wide st (n := q) (by omega) qN fit (empty q (by omega) qN)
        (y := pt j (pt j o (-(j.s.Q:ℤ))) (pit j false m)) sq (by rw [pe,e4]; linarith) (by rw [pe]; linarith) with h|⟨_,r,_,_,yr,ad⟩
      · rw [a1.2.1] at h; exact absurd h (lt_irrefl _)
      · have : pit j false m = r := by
          have h : pit j false m*(j.s.B:ℤ) = r*j.s.B := by
            have := yr
            unfold pt at this
            linarith
          exact mul_right_cancel₀ B0.ne' h
        change ((j.data (pt j (pt j o (-(j.s.Q:ℤ))) (pit j false m)) (date a q)).repair.addr.val:ℤ) = _
        rw [ad,this]; simp [sign]; ring
    · have s0 : Ext.Site j (pt j (pt j o (-(j.s.Q:ℤ))) (pit j false m)) a N := by
        obtain ⟨k0,kQ⟩ := pit_body (j := j) (D := false) m1 mQ
        exact sites (pt j o (-(j.s.Q:ℤ))) (by rw [zo,e4]; linarith) (by rw [zo]; linarith) _ (abs_le.mpr ⟨by omega,by omega⟩)
      exact grown_age s0 (is.trans sq) qN (by have h := off m m1 mQ; rwa [← limb_left] at h) a1.2.1
  have sibs : ∀ m, m+1 ≤ j.s.Q → siblings (limb j (pt j o (-(j.s.Q:ℤ))) a false m q) (limb j (pt j o (-(j.s.Q:ℤ))) a false (m+1) q) false := by
    intro m mQ
    have h := (A m (by omega)).2.2
    rw [← limb_left,← limb_left] at h
    exact Thirteen.swap _ _ true h
  have good : ∀ m, m ≤ j.s.Q → limbGood j (pt j o (-(j.s.Q:ℤ))) a false m q := fun m mQ => by
    rcases Nat.eq_zero_or_pos m with rfl|h
    · exact .inl ⟨rfl,rootOk⟩
    · exact .inr ⟨h,arms m h mQ⟩
  refine ⟨arms,fun m m1 mQ => limb_touch (good m (by omega)) (good _ mQ) ?_ (sibs m mQ),fun _ =>
    limb_touch (good 0 (by omega)) (good 1 (by omega)) (by omega) (sibs 0 (by omega))⟩
  exact Nat.zero_lt_of_lt (arms m m1 (by omega)).2.2

end
end Gacs.Paper.SteadyBirth
