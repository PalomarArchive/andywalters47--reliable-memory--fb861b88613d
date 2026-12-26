module

public import Cont.Oldgone
public import Cont.Lefthot

/-! **A sender from the left makes the target stand**, on clean ground over an empty body. The row of the sender runs over a stretch up to
the date hi, near the end of its period. Its arm fills the body, stays full, comes to its last age and the new row stands. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open Gacs.Paper.Frontier.WorkBand Stage.Ballot
open scoped Classical ENNReal
noncomputable section

section row
variable {p : Design} {d : ℝ} {j : Stage p d} {z o k : ℤ} {a N N₁ n i m : ℕ} {lo hi : Time}

theorem landClean.trunc (R : landClean j o a N) (h : n ≤ N) : landClean j o a n := fun z l u => by
  have C := (R z l u).part (m := 0) (n := n) (by omega)
  rwa [Nat.add_zero] at C

theorem root_row : limbAge j (pt j o j.s.Q) a true 0 n = rowAge j o a ((j.s.Q:ℤ)-1) n := by
  have p0 : pt j (pt j o j.s.Q) (pit j true 0) = pt j o ((j.s.Q:ℤ)-1) := by
    rw [root_end (o := o) (D := true) (by simp [sign])]; unfold endOf; simp
  unfold limbAge limb
  rw [p0]
  rfl

theorem root_height : limbAge j (pt j o j.s.Q) a true 0 n = heightAt j o (endIx j.s true) (date a n) := by
  rw [← limb_ext,root_end (o := o) (D := true) (by simp [sign]),ageAt_root]

/-- **The root over a stretch**: it is ready, its age only rises, and at the end it is near its last ages. -/
theorem sending_root {pivot : ℕ} (b : Stretch j o lo hi pivot) (half : pivot = j.s.Q/2)
    (flags : ∀ t ∈ Set.Icc lo hi, ∀ i < j.s.Q, j.s.process < Ballot.ageAt j (Nineteen.place j.s o i) t →
      (j.cell (j.h (Nineteen.place j.s o i) t)).2.core.val.growing true = true)
    (dye : dyed j o lo hi)
    (C : Clean j (pt j o j.s.Q) a N) (from₀ : lo+2818*j.s.high ≤ date a 0) (to₀ : date a N ≤ hi) (full : hi < date a (N+1))
    (early : highN j.s ≤ n) (ready : growAt j.s < limbAge j (pt j o j.s.Q) a true 0 n) :
    (∀ q, n ≤ q → q ≤ N → limbRoot j (pt j o j.s.Q) a true q) ∧ linkAt j.s+1 < limbAge j (pt j o j.s.Q) a true 0 N := by
  subst half
  have two := two_le j
  have Q2 := (stages j.s).1
  have lo0 : lo ≤ date a 0 := le_self_add.trans from₀
  have d0 : ∀ i, date a 0 ≤ date a i := fun i => date_le.mpr (Nat.zero_le i)
  have lined := lined_of_strip b.strip (a := a) (r := 0) (N := N) from₀ to₀
  have p0 : pt j (pt j o j.s.Q) (pit j true 0) = pt j o ((j.s.Q:ℤ)-1) := by
    rw [root_end (o := o) (D := true) (by simp [sign])]; unfold endOf; simp
  have row (q : ℕ) (qN : q ≤ N) : (limb j (pt j o j.s.Q) a true 0 q).kind = .member ∧
      (limb j (pt j o j.s.Q) a true 0 q).addr.val = pit j true 0+sign true*j.s.Q ∧ (limb j (pt j o j.s.Q) a true 0 q).frozen.val = 0 := by
    have cl := lined.1.row q (Nat.zero_le _) qN ((j.s.Q:ℤ)-1) (by omega) (by omega)
    unfold limb
    rw [p0]
    refine ⟨cl.1.1,?_,cl.2.1⟩
    refine (show _ = (j.s.Q:ℤ)-1 from cl.1.2).trans ?_
    simp [pit,sign]
    ring
  have low (q : ℕ) (qN : q ≤ N) : limbAge j (pt j o j.s.Q) a true 0 q < j.s.U-1 := by
    have := lined.2 q (Nat.zero_le _) qN ((j.s.Q:ℤ)-1) (by omega) (by omega)
    rw [root_row]
    omega
  have pr := grow_process C.fund
  have pl : Nineteen.place j.s o (j.s.Q-1) = pt j o ((j.s.Q:ℤ)-1) := (rootAt_place (j := j) (o := o)).symm
  have good (q : ℕ) (qN : q ≤ N) (h : growAt j.s < limbAge j (pt j o j.s.Q) a true 0 q) : limbRoot j (pt j o j.s.Q) a true q := by
    have fg := flags (date a q) ⟨lo0.trans (d0 q),(date_le.mpr qN).trans to₀⟩ (j.s.Q-1) (by omega) (by
      change j.s.process < heightAt j o (endIx j.s true) (date a q); rw [← root_height]; omega)
    rw [pl] at fg
    refine ⟨(row q qN).1,(row q qN).2.1,?_,(row q qN).2.2,fun i e old => ?_⟩
    · unfold limb
      rw [p0]
      exact fg
    · obtain ⟨w,dw⟩ := dye
      have k1 := dw (date a q) ⟨lo0.trans (d0 q),(date_le.mpr qN).trans to₀⟩ (j.s.Q-1) (by omega) (by
        change growAt j.s < heightAt j o (endIx j.s true) (date a q); rw [← root_height]; exact h)
      have k2 := dw (date a i) ⟨lo0.trans (d0 i),(date_le.mpr (by omega)).trans to₀⟩ (j.s.Q-1) (by omega) (by
        change growAt j.s < heightAt j o (endIx j.s true) (date a i); rw [← root_height]; exact old)
      rw [pl] at k1 k2
      unfold limb
      rw [p0]
      exact k1.trans k2.symm
  constructor
  · intro q nq
    have key : q ≤ N → growAt j.s < limbAge j (pt j o j.s.Q) a true 0 q := by
      induction q, nq using Nat.le_induction with
      | base => exact fun _ => ready
      | succ q nq ih =>
        intro qN
        have h := ih (by omega)
        have live : (limb j (pt j o j.s.Q) a true 0 (q+1)).kind.live := by rw [(row (q+1) qN).1]; trivial
        rcases (C.limb_step (D := true) (m := 0) (Nat.zero_le _) (by omega) qN (.inl ⟨rfl,good q (by omega) h⟩) live (low q (by omega))).2.2.2 with e|⟨e,_⟩ <;> omega
    exact fun qN => good q qN (key qN)
  · have lh : lo ≤ hi := (lo0.trans (d0 N)).trans to₀
    have r1 := b.strip.rows hi ⟨lh,le_rfl⟩
    have pq : j.s.Q/2 < j.s.Q := by omega
    have on : j.s.Q-1 < j.s.Q := by omega
    have move := pitch_distance (n := j.s.Q-j.s.Q/2) r1.2.1 on (j.s.Q/2) pq (by omega) (by omega)
    have late := b.late
    unfold belowAt at late
    simp only [ite_true] at late
    have step : hi ≤ date a N+((1:ℕ):Time)*j.s.high := by
      refine full.le.trans ?_
      rw [date_add]
      have H1 : (1:Time) ≤ j.s.high := by rw [← high_cast]; exact_mod_cast highN_pos j
      push_cast
      rw [one_mul]
      gcongr
    have dr := b.drift (i := endIx j.s true) (end_on j.s true).1 (lo0.trans (d0 N)) to₀ le_rfl step
    have e : heightAt j o (endIx j.s true) hi = (stateRow j.r j.h o hi (j.s.Q-1)).age.val := rfl
    rw [root_height]
    rw [e] at dr
    unfold linkAt
    have := big_age C.fund
    omega

end row

/-- **The arm is full long before the stretch ends.** -/
theorem sending_long {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {o : ℤ} {lo hi : Time} {a N s i : ℕ}
    (b : Stretch j o lo hi (j.s.Q/2)) (C : Clean j o a N) (start : lo+2818*j.s.high ≤ date a 0) (stop : date a N ≤ hi)
    (full : hi < date a (N+1)) (iQ : i < j.s.Q) (sN : s ≤ N) (low : heightAt j o i (date a s) ≤ growAt j.s+growR j+4)
    (top : linkAt j.s+1 < heightAt j o i (date a N)) : s+99000000001*(j.s.Q*highN j.s) ≤ N := by
  by_contra! c
  have q := (stages j.s).1
  have X0 : 0 < j.s.Q*highN j.s := Nat.mul_pos (by omega) (highN_pos j)
  have e : growN j*highN j.s = 300000000000*(j.s.Q*highN j.s) := by unfold growN; ring
  have r := stretch_rise b C start stop full iQ (u := date a s) (q := date a N) (date_le.mpr (Nat.zero_le _)) (date_le.mpr sN) stop (by
    rw [← high_cast,← Nat.cast_mul,← date_add,e]
    exact date_le.mpr (by omega))
  have big := big_age C.fund
  have e1 : linkAt j.s = j.s.U-2*j.s.Q := rfl
  have e2 : growAt j.s = j.s.U-10200000000*j.s.Q-3000000000*j.s.Q := rfl
  have e3 : growR j = 2300000000*j.s.Q := rfl
  omega

section sends
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {x o : ℤ} {T lo lo' hi : Time} {a N N₁ m₀ : ℕ}

/-- **A left sender makes the target stand.** The stretch of its row ends at hi, the date N₁ of the strip. The target is empty from m₀
to N₁, and so is each overlapping base. -/
theorem left_sends (init : j.startBirth) (G : guarded j.r j.h x T true) (low : x-2*(j.s.next.B:ℤ) ≤ pt j o j.s.Q)
    (high : pt j o j.s.Q ≤ x+2*(j.s.next.B:ℤ)) (from₀ : T+((533*(j.s.Q*highN j.s):ℕ):Time) ≤ date a m₀)
    (to₀ : date a N ≤ T+2*j.s.next.high)
    (L : Law j.s j.M) (cell : L.cell = j.cell) {pivot : ℕ} (b : Stretch j o lo hi pivot) (half : pivot = j.s.Q/2)
    (flags : ∀ t ∈ Set.Icc lo hi, ∀ i < j.s.Q, j.s.process < Ballot.ageAt j (Nineteen.place j.s o i) t →
      (j.cell (j.h (Nineteen.place j.s o i) t)).2.core.val.growing true = true)
    (R : landClean j o a N) (start : lo+2818*j.s.high ≤ date a 0) (stop : date a N₁ ≤ hi) (full : hi < date a (N₁+1))
    (dry : j.rimClear o lo (date a N)) (wide : 160000000000000000 ≤ j.s.Q) (K : 4096 ≤ j.s.plan.K)
    (calm : bareN j+1000*(j.s.Q*highN j.s) ≤ m₀) (late : Ext.clearN j ≤ m₀) (fit : Ext.clearN j+warmup j ≤ N₁)
    (long : m₀+4000*(j.s.Q*highN j.s) ≤ N₁)
    (early : ∀ q, lo ≤ q → q ≤ date a (m₀+6*highN j.s+2) → heightAt j o (endIx j.s true) q ≤ growAt j.s)
    (far : farSide j o a N₁ lo)
    (empty : ∀ i, m₀ ≤ i → i ≤ N₁ → bare j (pt j o j.s.Q) (date a i))
    (clear : ∀ i, m₀ ≤ i → i ≤ N₁ → ∀ z', z' ≠ pt j o j.s.Q → |z'-pt j o j.s.Q| < (j.s.Q:ℤ)*j.s.B → bare j z' (date a i))
    (east : ∀ y, o+2*((j.s.Q:ℤ)*j.s.B) ≤ y → y < o+2*((j.s.Q:ℤ)*j.s.B)+2*j.s.B → ∀ q, date a m₀ ≤ q → q ≤ date a N₁ →
      j.M.L.present (j.h y q) → glimpsed j.M j.h (o+2*((j.s.Q:ℤ)*j.s.B)-j.s.B) true y q → ¬announces (L.look j.h y q) false)
    (dr : dryRow j (pt j o j.s.Q) lo' (date a N)) (back : lo'+attribSpan j.s+400*j.s.high ≤ date a 0) (warm : 2*j.s.high ≤ lo')
    (size : N ≤ 5000000000000000*(j.s.Q*lowN j.s)) (O : Order j (pt j o j.s.Q) a N true)
    (room : N₁+7000000000000*(j.s.Q*highN j.s) ≤ N) :
    ∃ c, T ≤ c ∧ c ≤ date a N ∧ captures j.r j.h (pt j o j.s.Q) c ∧ standing j.r j.h (pt j o j.s.Q) c := by
  have two := two_le j
  have Q2 := (stages j.s).1
  have H := highN_pos j
  have B0 : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have QB : 0 < (j.s.Q:ℤ)*j.s.B := mul_pos (by omega) B0
  have zo : pt j o j.s.Q = o+(j.s.Q:ℤ)*j.s.B := rfl
  have e1 : ((j.s.Q:ℤ)+2)*j.s.B = (j.s.Q:ℤ)*j.s.B+2*j.s.B := by ring
  have P : Clean j o a N := R o (by rw [e1]; linarith) (by linarith)
  have C : Clean j (pt j o j.s.Q) a N := R _ (by rw [e1,zo]; linarith) (by rw [zo]; linarith)
  have R₁ : landClean j o a N₁ := R.trunc (by omega)
  have C₁ : Clean j (pt j o j.s.Q) a N₁ := R₁ _ (by rw [e1,zo]; linarith) (by rw [zo]; linarith)
  have l : lo+j.s.high < date a 0 := by
    refine lt_of_lt_of_le ?_ start
    have H1 : 0 < j.s.high := by rw [← high_cast]; exact_mod_cast H
    calc lo+j.s.high < lo+j.s.high+2817*j.s.high := lt_add_of_pos_right _ (mul_pos (by norm_num) H1)
      _ = _ := by ring
  have one : 160000000000000000*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ wide
  have eL : limbN j ≤ 1600*(j.s.Q*highN j.s) := by
    have : limbN j = due j.s.Q (4*j.s.Q) j.s.Q*highN j.s+264*(j.s.Q*highN j.s)+267*highN j.s := rfl
    have h : due j.s.Q (4*j.s.Q) j.s.Q ≤ 1264*j.s.Q+2 := by unfold due; omega
    have := Nat.mul_le_mul_right (highN j.s) h
    have : (1264*j.s.Q+2)*highN j.s = 1264*(j.s.Q*highN j.s)+2*highN j.s := by ring
    omega
  obtain ⟨s,n,ms,sn,nN,hs,F⟩ := left_limb L cell b half flags (dyed_of b) R₁ start stop full wide K (by omega) late fit early far
    (fun i mi iN z' z0 z1 => by
      by_cases e : z' = pt j o j.s.Q
      · rw [e]; exact empty i mi iN
      · exact clear i mi iN z' e (by rw [zo,abs_lt]; constructor <;> linarith)) east
  obtain ⟨roots,top⟩ := sending_root b half flags (dyed_of b) C₁ start stop full (n := s) (by omega)
    (by rw [root_height]; exact (hs s le_rfl (by omega)).1)
  subst half
  have ln := sending_long b (R₁ o (by rw [e1]; linarith) (by linarith)) start stop full (end_on j.s true).1 (by omega) (hs s le_rfl (by omega)).2
    (by rw [← root_height]; exact top)
  have big := big_age P.fund
  have eK : linkAt j.s = j.s.U-2*j.s.Q := rfl
  have whole₁ : ∀ i, N₁ ≤ i+4000*(j.s.Q*highN j.s) → i ≤ N₁ → whole j o a i := fun i _ iN =>
    whole_of_cohort (b.strip.rows _ ⟨(le_self_add.trans start).trans (date_le.mpr (Nat.zero_le i)),(date_le.mpr iN).trans stop⟩).cohort
  obtain ⟨e,e0,e2,gone⟩ := P.old_gone R.arms dry l wide whole₁ (by omega) (k := (j.s.Q:ℤ)-1) (by omega) (by omega)
    (by rw [← root_row]; omega) K room
  obtain ⟨c,c0,c1,cap,st⟩ := Clean.arm_stands (D := true) (z := pt j o j.s.Q) (s := s) (N₁ := N₁) (e := e) init G low high
    (from₀.trans (date_le.mpr ms.le)) to₀ P R.arms dry l K wide (by simp [sign]) (u := 0) tame_left (by omega) C dr back warm size O
    (fun z' ne near => by
      have h := abs_lt.mp near
      rw [zo] at h
      exact R z' (by rw [e1]; linarith [h.1]) (by linarith [h.2]))
    (by omega) (fun q x y => F q x (by omega)) ln
    (fun z' ne near i si iN => clear i (by omega) iN z' ne near)
    roots (fun q _ _ F m m1 mQ _ dir g => grow_ext (F.arms m m1 mQ).1 dir g) top e0
    (fun n x y rt => by
      rw [root_row]
      have p0 : Ext.spot j (endOf j o true) true ((0:ℕ):ℤ) = pt j o ((j.s.Q:ℤ)-1) := by
        show pt j (pt j o ((j.s.Q:ℤ)-1)) (1*((0:ℕ):ℤ)) = _
        unfold pt; push_cast; ring
      refine gone n x y _ ⟨?_,?_⟩
      · have := rt.1; rw [p0] at this; exact this
      · have := rt.2; rw [p0] at this; exact this)
    (by omega)
  exact ⟨c,c0,c1,cap,st⟩

end sends
end
end Gacs.Paper.SteadyBirth
