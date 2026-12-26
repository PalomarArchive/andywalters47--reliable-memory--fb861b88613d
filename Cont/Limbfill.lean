module

public import Cont.Leftfill
public import Cont.Limbside

/-! **The filled body is a full young arm.** `left_fill` gives growth cells which are siblings. Here their addresses and ages are
read off, so that the chain is a `limbFull`. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open Gacs.Paper.Frontier.WorkBand Stage.Ballot
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z o : ℤ} {a N n m m₀ q i₀ : ℕ} {t lo hi : Time} {D : Bool}

/-- The payload is ready before the growth window. -/
theorem grow_process (F : funded j.s) : j.s.process ≤ growAt j.s := by
  have h : 2*(shrinkAges+expandAges) ≤ j.s.plan.R*j.s.next.P := F
  have c2 : 2*(shrinkAges+expandAges) = 26400000000 := by decide
  rw [c2] at h
  have m := Nat.mul_le_mul_right j.s.Q h
  have g := grow_place F
  have st := (stages j.s).2.2.2.2
  have e : j.s.growing = j.s.process+j.s.plan.R*j.s.next.P*j.s.Q := rfl
  omega

/-- A growth cell which was not there at an earlier date is over growAt. -/
theorem grown_age {x : ℤ} (S : Ext.Site j x a N) (iq : i₀ ≤ q) (qN : q ≤ N) (off : (j.data x (date a i₀)).kind ≠ .growth D)
    (on : (j.data x (date a q)).kind = .growth D) : growAt j.s < Ext.ageOf j x (date a q) := by
  have w : Ext.wing j x D (date a q) := .inr on
  obtain ⟨f,fq,all,st⟩ := run_start (P := fun i => Ext.wing j x D (date a i)) w
  have keep : ∀ i, f ≤ i → i ≤ q → (j.data x (date a i)).kind = .growth D := fun i x y =>
    ((S.kind_keep y qN fun r u v => all r (by omega) v).symm).trans on
  have fi : i₀ < f := by
    by_contra! h
    exact off (keep i₀ h iq)
  obtain ⟨r,rfl⟩ : ∃ r, f = r+1 := ⟨f-1,by omega⟩
  obtain ⟨u,_,g⟩ := S.source (n := r) (by omega) (st.resolve_left (by omega)) (all _ le_rfl fq)
  have h := (g.grow (keep _ le_rfl fq)).2
  rw [g.age] at h
  exact h.trans_le (S.keeps fq qN fun i x y => Ext.wing_arm (all i x y)).2

/-- Siblings of the chain have layered ages. -/
theorem limb_touch (gx : limbGood j z a D m n) (gy : limbGood j z a D (m+1) n) (pos : 0 < limbAge j z a D m n)
    (sib : siblings (limb j z a D m n) (limb j z a D (m+1) n) D) : limbTouch j z a D m n := by
  have ah := limb_ahead gx gy
  have gy0 : 0 < limbAge j z a D (m+1) n := by
    rcases gy with ⟨h,_⟩|⟨_,h⟩
    · omega
    · exact Nat.zero_lt_of_lt h.2.2
  unfold limbAge at pos gy0
  have ink : (limb j z a D m n).dominant = (limb j z a D (m+1) n).dominant := by
    have ky : (limb j z a D (m+1) n).kind = .growth D := by
      rcases gy with ⟨h,_⟩|⟨_,h⟩
      · omega
      · exact h.1
    have ay : Thirteen.along (limb j z a D (m+1) n).kind := by rw [ky]; cases D <;> simp [Thirteen.along]
    rcases sib.2.2.1 with w|w
    · rcases gx.kind with e|e
      · exact (w.2.2.2.1.1 e ky).2
      · exact (w.2.2.2.1.2 (by rw [e]; cases D <;> simp [Thirteen.along]) ay).2
    · have h := w.crossing
      rcases h with ⟨_,l⟩|⟨h,_⟩
      · unfold Thirteen.cutPair at l; omega
      · exact absurd h (not_lt.mpr (le_of_lt ah))
  obtain ⟨_,_,w,c,_⟩ := sib
  refine ⟨?_,?_,c,ink⟩ <;> unfold limbAge
  all_goals
    rcases w with w|w
    · rcases w.1 with ⟨_,l⟩|⟨h,_⟩
      · first | exact l.1 | exact l.2
      · exact absurd h (not_lt.mpr (le_of_lt ah))
    · rcases w.crossing with ⟨_,l⟩|⟨_,l⟩ <;> unfold Thirteen.cutPair at l <;> omega

theorem limb_pos (m : ℕ) : pt j (pt j o j.s.Q) (pit j true m) = rootAt j o+(m:ℤ)*j.s.B := by
  unfold rootAt pt
  simp only [pit,ite_true]
  ring

/-- **A left sender makes a full young arm.** -/
theorem left_limb (L : Law j.s j.M) (cell : L.cell = j.cell) {pivot : ℕ} (b : Stretch j o lo hi pivot) (half : pivot = j.s.Q/2)
    (flags : ∀ t ∈ Set.Icc lo hi, ∀ i < j.s.Q, j.s.process < Ballot.ageAt j (Nineteen.place j.s o i) t →
      (j.cell (j.h (Nineteen.place j.s o i) t)).2.core.val.growing true = true)
    (dye : dyed j o lo hi)
    (R : landClean j o a N) (from₀ : lo+2818*j.s.high ≤ date a 0) (to₀ : date a N ≤ hi) (full : hi < date a (N+1))
    (wide : 160000000000000000 ≤ j.s.Q) (K : 4096 ≤ j.s.plan.K)
    (calm : bareN j ≤ m₀) (late : Ext.clearN j ≤ m₀) (fit : Ext.clearN j+warmup j ≤ N)
    (early : ∀ q, lo ≤ q → q ≤ date a (m₀+6*highN j.s+2) → heightAt j o (endIx j.s true) q ≤ growAt j.s)
    (far : farSide j o a N lo)
    (empty : ∀ i, m₀ ≤ i → i ≤ N → ∀ z, o+(j.s.Q:ℤ)*j.s.B ≤ z → z < o+2*((j.s.Q:ℤ)*j.s.B) → bare j z (date a i))
    (east : ∀ y, o+2*((j.s.Q:ℤ)*j.s.B) ≤ y → y < o+2*((j.s.Q:ℤ)*j.s.B)+2*j.s.B → ∀ q, date a m₀ ≤ q → q ≤ date a N →
      j.M.L.present (j.h y q) → glimpsed j.M j.h (o+2*((j.s.Q:ℤ)*j.s.B)-j.s.B) true y q → ¬announces (L.look j.h y q) false) :
    ∃ s n, m₀ < s ∧ s+2*highN j.s ≤ n ∧ n ≤ N ∧
      (∀ q, s ≤ q → q ≤ n → growAt j.s < heightAt j o (endIx j.s true) (date a q) ∧
        heightAt j o (endIx j.s true) (date a q) ≤ growAt j.s+growR j+4) ∧
      ∀ q, s ≤ q → q ≤ n → limbFull j (pt j o j.s.Q) a true q := by
  obtain ⟨n,c,v,t,nN,mc,cv,vc,vt,tv,tn,cn,cTall,above,⟨i₀,i0,ic,off⟩,arm⟩ :=
    left_fill L cell b half flags dye R from₀ to₀ full wide K calm late fit early far empty east
  subst half
  have B0 : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have two := two_le j
  have q210 := (stages j.s).1
  have Q2 : (210:ℤ) ≤ j.s.Q := by exact_mod_cast q210
  have QB : 210*(j.s.B:ℤ) ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right Q2 B0.le
  have hN := highN_pos j
  have hc : ((highN j.s:ℕ):Time) = j.s.high := high_cast j.s
  have up : j.M.P.upper = j.s.high := rfl
  have e1 : ((j.s.Q:ℤ)+2)*j.s.B = (j.s.Q:ℤ)*j.s.B+2*j.s.B := by ring
  have zo : pt j o j.s.Q = o+(j.s.Q:ℤ)*j.s.B := rfl
  have lined := lined_of_strip b.strip (a := a) (r := 0) (N := N) from₀ to₀
  have st : ∀ i, i ≤ N → upright j o (date a i) := fun i iN k k0 kQ => (lined.1.row i (Nat.zero_le _) iN k k0 kQ).1
  have lo0 : lo ≤ date a 0 := le_self_add.trans from₀
  have d0 : ∀ i, date a 0 ≤ date a i := fun i => date_le.mpr (Nat.zero_le i)
  have clean : ∀ z, o-(j.s.Q:ℤ)*j.s.B < z → z < o+(j.s.Q:ℤ)*j.s.B → Clean j z a N := fun z l u =>
    R z (by rw [e1]; linarith) (by linarith)
  have sites : ∀ y, o+(j.s.Q:ℤ)*j.s.B ≤ y → y < o+2*((j.s.Q:ℤ)*j.s.B) → ∀ i : ℤ, |i| ≤ j.s.Q → Ext.Site j (pt j y i) a N := by
    intro y y0 y1 i hi'
    have h := abs_le.mp hi'
    have h1 : i*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right h.2 B0.le
    have h2 : -(j.s.Q:ℤ)*j.s.B ≤ i*j.s.B := mul_le_mul_of_nonneg_right h.1 B0.le
    refine (R _ ?_ ?_).site0
    · unfold pt; rw [e1]; linarith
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
        _ ≤ ((v+((j.s.Q+2:ℕ):Time)*pace j.M 1+((pauseN j:ℕ):Time)+((pauseN j:ℕ):Time))+j.s.high)+4*j.s.high := by
          rw [Nat.cast_mul,hc]
          gcongr
          · refine tv.trans ?_
            refine le_trans ?_ le_self_add
            gcongr
            omega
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
  have ez' : pt j o j.s.Q = pt j o (sign true*j.s.Q) := by simp [sign]
  have r0 : limbAge j (pt j o j.s.Q) a true 0 q = heightAt j o (endIx j.s true) (date a q) := by
    rw [← limb_ext,root_end ez',ageAt_root]
  have cl := lined.1.row q (Nat.zero_le _) qN ((j.s.Q:ℤ)-1) (by omega) (by omega)
  have p0 : pt j (pt j o j.s.Q) (pit j true 0) = pt j o ((j.s.Q:ℤ)-1) := by rw [root_end ez']; unfold endOf; simp
  have rootOk : limbRoot j (pt j o j.s.Q) a true q := by
    have pr := grow_process (R o (by rw [e1]; linarith) (by linarith)).fund
    have fg := flags (date a q) ⟨lo0.trans (d0 q),(date_le.mpr qN).trans to₀⟩ (j.s.Q-1) (by omega) (by
      change j.s.process < heightAt j o (endIx j.s true) (date a q); omega)
    have pl : Nineteen.place j.s o (j.s.Q-1) = pt j o ((j.s.Q:ℤ)-1) := (rootAt_place (j := j) (o := o)).symm
    rw [pl] at fg
    unfold limbRoot limb
    rw [p0]
    refine ⟨cl.1.1,?_,fg,cl.2.1,fun i e old => ?_⟩
    swap
    · obtain ⟨w,dw⟩ := dye
      have ri : limbAge j (pt j o j.s.Q) a true 0 i = heightAt j o (endIx j.s true) (date a i) := by
        rw [← limb_ext,root_end ez',ageAt_root]
      have k1 := dw (date a q) ⟨lo0.trans (d0 q),(date_le.mpr qN).trans to₀⟩ (j.s.Q-1) (by omega) hq
      have k2 := dw (date a i) ⟨lo0.trans (d0 i),(date_le.mpr (by omega)).trans to₀⟩ (j.s.Q-1) (by omega) (by
        change growAt j.s < heightAt j o (endIx j.s true) (date a i); rw [← ri]; exact old)
      rw [pl] at k1 k2
      exact k1.trans k2.symm
    refine (show _ = (j.s.Q:ℤ)-1 from cl.1.2).trans ?_
    simp [pit,sign]
    ring
  have arms : ∀ m, 1 ≤ m → m ≤ j.s.Q → limbArm j (pt j o j.s.Q) a true m q := by
    intro m m1 mQ
    have a1 := A (m-1) (by omega)
    rw [show m-1+1 = m by omega,← limb_pos] at a1
    have mz : ((m:ℕ):ℤ)-1 = pit j true m := by simp [pit]
    have h1 : (1:ℤ)*j.s.B ≤ (m:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast m1) B0.le
    have hQ : (m:ℤ)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast mQ) B0.le
    have e2 : ((j.s.Q:ℤ)-1)*j.s.B = (j.s.Q:ℤ)*j.s.B-j.s.B := by ring
    have rt := rootAt_eq (j := j) (o := o)
    have pe := limb_pos (j := j) (o := o) m
    refine ⟨a1.2.1,?_,?_⟩
    · rcases Ext.kinds_right sites clean wide st (n := q) (by omega) qN fit (empty q (by omega) qN)
        (y := pt j (pt j o j.s.Q) (pit j true m)) (by rw [pe,rt,e2]; linarith) (by rw [pe,rt]; linarith) with h|⟨_,r,_,_,yr,ad⟩
      · rw [a1.2.1] at h; exact absurd h (lt_irrefl _)
      · have : pit j true m = r := by
          have h : pit j true m*(j.s.B:ℤ) = r*j.s.B := by
            have := yr
            unfold pt at this
            linarith
          exact mul_right_cancel₀ B0.ne' h
        change ((j.data (pt j (pt j o j.s.Q) (pit j true m)) (date a q)).repair.addr.val:ℤ) = _
        rw [ad,this]; simp [sign]
    · have s0 : Ext.Site j (pt j (pt j o j.s.Q) (pit j true m)) a N := by
        obtain ⟨k0,kQ⟩ := pit_body (j := j) (D := true) m1 mQ
        exact sites (pt j o j.s.Q) (by rw [zo]) (by rw [zo]; linarith) _ (abs_le.mpr ⟨by omega,by omega⟩)
      exact grown_age s0 (is.trans sq) qN (by have h := off m m1 mQ; rwa [← limb_pos] at h) a1.2.1
  have sibs : ∀ m, m+1 ≤ j.s.Q → siblings (limb j (pt j o j.s.Q) a true m q) (limb j (pt j o j.s.Q) a true (m+1) q) true := by
    intro m mQ
    have h := (A m (by omega)).2.2
    rw [← limb_pos,← limb_pos] at h
    exact Thirteen.swap _ _ false h
  have good : ∀ m, m ≤ j.s.Q → limbGood j (pt j o j.s.Q) a true m q := fun m mQ => by
    rcases Nat.eq_zero_or_pos m with rfl|h
    · exact .inl ⟨rfl,rootOk⟩
    · exact .inr ⟨h,arms m h mQ⟩
  refine ⟨arms,fun m m1 mQ => limb_touch (good m (by omega)) (good _ mQ) ?_ (sibs m mQ),fun _ =>
    limb_touch (good 0 (by omega)) (good 1 (by omega)) (by omega) (sibs 0 (by omega))⟩
  exact Nat.zero_lt_of_lt (arms m m1 (by omega)).2.2

end
end Gacs.Paper.SteadyBirth
