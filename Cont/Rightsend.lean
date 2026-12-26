module

public import Cont.Leftsend
public import Cont.Rightlimb
public import Cont.Hush

/-! **A sender from the right makes the target stand**, as `left_sends`, under one more condition: nothing grows to the right over the
target or from beyond it (`still`, `west`, `tame`). -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open Gacs.Paper.Frontier.WorkBand Stage.Ballot
open scoped Classical ENNReal
noncomputable section

section row
variable {p : Design} {d : ℝ} {j : Stage p d} {z o k : ℤ} {a N N₁ n i m : ℕ} {lo hi : Time}

theorem landRight.trunc (R : landRight j o a N) (h : n ≤ N) : landRight j o a n := fun z l u => by
  have C := (R z l u).part (m := 0) (n := n) (by omega)
  rwa [Nat.add_zero] at C

theorem tail_row : limbAge j (pt j o (-(j.s.Q:ℤ))) a false 0 n = rowAge j o a 0 n := by
  have p0 : pt j (pt j o (-(j.s.Q:ℤ))) (pit j false 0) = pt j o 0 := by
    rw [root_end (o := o) (D := false) (by simp [sign])]; unfold endOf; simp
  unfold limbAge limb
  rw [p0]
  rfl

theorem tail_height : limbAge j (pt j o (-(j.s.Q:ℤ))) a false 0 n = heightAt j o (endIx j.s false) (date a n) := by
  rw [← limb_ext,root_end (o := o) (D := false) (by simp [sign]),ageAt_left]

/-- **The root over a stretch**: it is ready, its age only rises, and at the end it is near its last ages. -/
theorem sending_tail {pivot : ℕ} (b : Stretch j o lo hi pivot) (half : pivot = j.s.Q/2)
    (flags : ∀ t ∈ Set.Icc lo hi, ∀ i < j.s.Q, j.s.process < Ballot.ageAt j (Nineteen.place j.s o i) t →
      (j.cell (j.h (Nineteen.place j.s o i) t)).2.core.val.growing false = true)
    (dye : dyed j o lo hi)
    (C : Clean j (pt j o (-(j.s.Q:ℤ))) a N) (from₀ : lo+2818*j.s.high ≤ date a 0) (to₀ : date a N ≤ hi) (full : hi < date a (N+1))
    (early : highN j.s ≤ n) (ready : growAt j.s < limbAge j (pt j o (-(j.s.Q:ℤ))) a false 0 n) :
    (∀ q, n ≤ q → q ≤ N → limbRoot j (pt j o (-(j.s.Q:ℤ))) a false q) ∧ linkAt j.s+1 < limbAge j (pt j o (-(j.s.Q:ℤ))) a false 0 N := by
  subst half
  have two := two_le j
  have Q2 := (stages j.s).1
  have lo0 : lo ≤ date a 0 := le_self_add.trans from₀
  have d0 : ∀ i, date a 0 ≤ date a i := fun i => date_le.mpr (Nat.zero_le i)
  have lined := lined_of_strip b.strip (a := a) (r := 0) (N := N) from₀ to₀
  have p0 : pt j (pt j o (-(j.s.Q:ℤ))) (pit j false 0) = pt j o 0 := by
    rw [root_end (o := o) (D := false) (by simp [sign])]; unfold endOf; simp
  have row (q : ℕ) (qN : q ≤ N) : (limb j (pt j o (-(j.s.Q:ℤ))) a false 0 q).kind = .member ∧
      (limb j (pt j o (-(j.s.Q:ℤ))) a false 0 q).addr.val = pit j false 0+sign false*j.s.Q ∧ (limb j (pt j o (-(j.s.Q:ℤ))) a false 0 q).frozen.val = 0 := by
    have cl := lined.1.row q (Nat.zero_le _) qN 0 (by omega) (by omega)
    unfold limb
    rw [p0]
    refine ⟨cl.1.1,?_,cl.2.1⟩
    refine (show _ = (0:ℤ) from cl.1.2).trans ?_
    simp [pit,sign]
  have low (q : ℕ) (qN : q ≤ N) : limbAge j (pt j o (-(j.s.Q:ℤ))) a false 0 q < j.s.U-1 := by
    have := lined.2 q (Nat.zero_le _) qN 0 (by omega) (by omega)
    rw [tail_row]
    omega
  have pr := grow_process C.fund
  have pl : Nineteen.place j.s o 0 = pt j o 0 := (left_place (j := j) (o := o)).symm.trans (by unfold pt; ring)
  have good (q : ℕ) (qN : q ≤ N) (h : growAt j.s < limbAge j (pt j o (-(j.s.Q:ℤ))) a false 0 q) : limbRoot j (pt j o (-(j.s.Q:ℤ))) a false q := by
    have fg := flags (date a q) ⟨lo0.trans (d0 q),(date_le.mpr qN).trans to₀⟩ 0 (by omega) (by
      change j.s.process < heightAt j o (endIx j.s false) (date a q); rw [← tail_height]; omega)
    rw [pl] at fg
    refine ⟨(row q qN).1,(row q qN).2.1,?_,(row q qN).2.2,fun i e old => ?_⟩
    · unfold limb
      rw [p0]
      exact fg
    · obtain ⟨w,dw⟩ := dye
      have k1 := dw (date a q) ⟨lo0.trans (d0 q),(date_le.mpr qN).trans to₀⟩ 0 (by omega) (by
        change growAt j.s < heightAt j o (endIx j.s false) (date a q); rw [← tail_height]; exact h)
      have k2 := dw (date a i) ⟨lo0.trans (d0 i),(date_le.mpr (by omega)).trans to₀⟩ 0 (by omega) (by
        change growAt j.s < heightAt j o (endIx j.s false) (date a i); rw [← tail_height]; exact old)
      rw [pl] at k1 k2
      unfold limb
      rw [p0]
      exact k1.trans k2.symm
  constructor
  · intro q nq
    have key : q ≤ N → growAt j.s < limbAge j (pt j o (-(j.s.Q:ℤ))) a false 0 q := by
      induction q, nq using Nat.le_induction with
      | base => exact fun _ => ready
      | succ q nq ih =>
        intro qN
        have h := ih (by omega)
        have live : (limb j (pt j o (-(j.s.Q:ℤ))) a false 0 (q+1)).kind.live := by rw [(row (q+1) qN).1]; trivial
        rcases (C.limb_step (D := false) (m := 0) (Nat.zero_le _) (by omega) qN (.inl ⟨rfl,good q (by omega) h⟩) live (low q (by omega))).2.2.2 with e|⟨e,_⟩ <;> omega
    exact fun qN => good q qN (key qN)
  · have lh : lo ≤ hi := (lo0.trans (d0 N)).trans to₀
    have r1 := b.strip.rows hi ⟨lh,le_rfl⟩
    have pq : j.s.Q/2 < j.s.Q := by omega
    have on : 0 < j.s.Q := by omega
    have move := pitch_distance (n := j.s.Q/2) r1.2.1 on (j.s.Q/2) pq (by omega) (by omega)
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
    have dr := b.drift (i := endIx j.s false) (end_on j.s false).1 (lo0.trans (d0 N)) to₀ le_rfl step
    have e : heightAt j o (endIx j.s false) hi = (stateRow j.r j.h o hi 0).age.val := rfl
    rw [tail_height]
    rw [e] at dr
    unfold linkAt
    have := big_age C.fund
    omega

end row

/-- **No order to extend is due at the arm of a right sender in the growth window**, if nothing beyond the target offers growth. -/
theorem right_hush {p : Design} {d : ℝ} {j : Stage p d} {o : ℤ} {a N₁ m₀ s : ℕ} (L : Law j.s j.M) (cell : L.cell = j.cell) (R₁ : landRight j o a N₁)
    (ms : m₀+2*highN j.s ≤ s)
    (roots : ∀ q, s ≤ q → q ≤ N₁ → limbRoot j (pt j o (-(j.s.Q:ℤ))) a false q)
    (west : Westcalm L o a m₀ N₁) :
    ∀ q, s ≤ q → q ≤ N₁ → limbFull j (pt j o (-(j.s.Q:ℤ))) a false q → ∀ m, 1 ≤ m → m ≤ j.s.Q →
      limbAge j (pt j o (-(j.s.Q:ℤ))) a false m q ≤ linkAt j.s →
      ∀ dir g, ¬dueExt (j.readControl (pt j (pt j o (-(j.s.Q:ℤ))) (pit j false m)) (date a q)) dir g := by
  have B0 : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have two := two_le j
  have QB : 0 < (j.s.Q:ℤ)*j.s.B := mul_pos (by omega) B0
  have zo : pt j o (-(j.s.Q:ℤ)) = o-(j.s.Q:ℤ)*j.s.B := by unfold pt; ring
  have Q3 : (2:ℤ)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) B0.le
  have e1 : ((j.s.Q:ℤ)+1)*j.s.B = (j.s.Q:ℤ)*j.s.B+j.s.B := by ring
  have e2 : ((j.s.Q:ℤ)+2)*j.s.B = (j.s.Q:ℤ)*j.s.B+2*j.s.B := by ring
  have C₁ : Clean j (pt j o (-(j.s.Q:ℤ))) a N₁ := R₁ _ (by rw [zo]; linarith) (by rw [zo]; linarith)
  have look (y : ℤ) (u : Time) : L.look j.h y u = j.readControl y u := by unfold Law.look; rw [cell]; rfl
  intro q sq qN F m m1 mQ y
  refine C₁.limb_hush qN F (roots q sq qN) m1 mQ y fun y y0 y1 ly wy => ?_
  rw [zo] at y0 y1
  have Cy : Clean j y a N₁ := R₁ y (by linarith) (by linarith)
  have e0 : pt j y 0 = y := by unfold pt; ring
  have w := C₁.warm
  have hc := high_cast j.s
  obtain ⟨u,u1,u2,f⟩ := wish_read (j := j) (y := y) (t := date a q) (fun v v1 v2 => by
      have := Cy.tests 0 (by omega) (by omega) v ((date_le.mpr (Nat.zero_le q)).trans (v2.le.trans
        (add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num)) _))) (v1.trans (date_le.mpr qN))
      rwa [e0] at this)
    (by
      change j.s.high ≤ _
      rw [← hc]
      unfold date
      exact_mod_cast (by omega : highN j.s ≤ a+q)) ly
  have grow := wish_grows f ly wy
  have back : date a m₀ ≤ u := by
    have : date a m₀+2*j.s.high ≤ u+2*j.s.high := by
      refine le_trans ?_ u2.le
      rw [← hc]
      unfold date
      exact_mod_cast (by omega : a+m₀+2*highN j.s ≤ a+q)
    exact le_of_add_le_add_right this
  have pre : j.M.L.present (j.h y u) := by
    refine (p.present j.n _).mpr fun e => ?_
    rcases grow.2.2.2.2.1 with x|x
    · rcases x.1 with k|k <;> exact Kind.noConfusion (e.symm.trans k)
    · exact Kind.noConfusion (e.symm.trans x.2)
  refine (west.near y (by linarith) (by linarith) u back (u1.le.trans (date_le.mpr qN)) pre).2 ?_
  rw [look]
  exact grow

section sends
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {x o : ℤ} {T lo lo' hi : Time} {a N N₁ m₀ : ℕ}

/-- **A right sender makes the target stand.** The stretch of its row ends at hi, the date N₁ of the strip. The target is empty from m₀
to N₁, and so is each overlapping base. Nothing grows into the target from the left. -/
theorem right_sends (init : j.startBirth) (G : guarded j.r j.h x T true) (low : x-2*(j.s.next.B:ℤ) ≤ pt j o (-(j.s.Q:ℤ)))
    (high : pt j o (-(j.s.Q:ℤ)) ≤ x+2*(j.s.next.B:ℤ)) (from₀ : T+((533*(j.s.Q*highN j.s):ℕ):Time) ≤ date a m₀)
    (to₀ : date a N ≤ T+2*j.s.next.high)
    (L : Law j.s j.M) (cell : L.cell = j.cell) {pivot : ℕ} (b : Stretch j o lo hi pivot) (half : pivot = j.s.Q/2)
    (flags : ∀ t ∈ Set.Icc lo hi, ∀ i < j.s.Q, j.s.process < Ballot.ageAt j (Nineteen.place j.s o i) t →
      (j.cell (j.h (Nineteen.place j.s o i) t)).2.core.val.growing false = true)
    (R : landRight j o a N) (start : lo+2818*j.s.high ≤ date a 0) (stop : date a N₁ ≤ hi) (full : hi < date a (N₁+1))
    (dry : j.rimClear o lo (date a N)) (wide : 160000000000000000 ≤ j.s.Q) (K : 4096 ≤ j.s.plan.K)
    (calm : bareN j+1000*(j.s.Q*highN j.s) ≤ m₀) (late : Ext.clearN j ≤ m₀) (fit : Ext.clearN j+warmup j ≤ N₁)
    (long : m₀+4000*(j.s.Q*highN j.s) ≤ N₁)
    (early : ∀ q, lo ≤ q → q ≤ date a (m₀+6*highN j.s+2) → heightAt j o (endIx j.s false) q ≤ growAt j.s)
    (empty : ∀ i, m₀ ≤ i → i ≤ N₁ → bare j (pt j o (-(j.s.Q:ℤ))) (date a i))
    (clear : ∀ i, m₀ ≤ i → i ≤ N₁ → ∀ z', z' ≠ pt j o (-(j.s.Q:ℤ)) → |z'-pt j o (-(j.s.Q:ℤ))| < (j.s.Q:ℤ)*j.s.B → bare j z' (date a i))
    (still : ∀ y, o-((j.s.Q:ℤ)+1)*j.s.B < y → y < o → ∀ q, date a m₀ ≤ q → q ≤ date a N₁ → Meek j y q)
    (west : Westcalm L o a m₀ N₁)
    {u : ℕ} (tame : Tame j (pt j o (-(j.s.Q:ℤ))) (a+u) (N-u) false) (um : u+1000*(j.s.Q*highN j.s) ≤ m₀)
    (dr : dryRow j (pt j o (-(j.s.Q:ℤ))) lo' (date a N)) (back : lo'+attribSpan j.s+400*j.s.high ≤ date a 0) (warm : 2*j.s.high ≤ lo')
    (size : N ≤ 5000000000000000*(j.s.Q*lowN j.s)) (O : Order j (pt j o (-(j.s.Q:ℤ))) a N false)
    (room : N₁+7000000000000*(j.s.Q*highN j.s) ≤ N) :
    ∃ c, T ≤ c ∧ c ≤ date a N ∧ captures j.r j.h (pt j o (-(j.s.Q:ℤ))) c ∧ standing j.r j.h (pt j o (-(j.s.Q:ℤ))) c := by
  have two := two_le j
  have Q2 := (stages j.s).1
  have H := highN_pos j
  have B0 : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have QB : 0 < (j.s.Q:ℤ)*j.s.B := mul_pos (by omega) B0
  have zo : pt j o (-(j.s.Q:ℤ)) = o-(j.s.Q:ℤ)*j.s.B := by unfold pt; ring
  have P : Clean j o a N := R o (by linarith) (by linarith)
  have C : Clean j (pt j o (-(j.s.Q:ℤ))) a N := R _ (by rw [zo]; linarith) (by rw [zo]; linarith)
  have R₁ : landRight j o a N₁ := R.trunc (by omega)
  have C₁ : Clean j (pt j o (-(j.s.Q:ℤ))) a N₁ := R₁ _ (by rw [zo]; linarith) (by rw [zo]; linarith)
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
  obtain ⟨s,n,ms,sn,nN,hs,F⟩ := right_limb L cell b half flags (dyed_of b) R₁ start stop full wide K (by omega) late fit early
    (fun i mi iN z' z0 z1 => by
      by_cases e : z' = pt j o (-(j.s.Q:ℤ))
      · rw [e]; exact empty i mi iN
      · exact clear i mi iN z' e (by rw [zo,abs_lt]; constructor <;> linarith)) still west
  obtain ⟨roots,top⟩ := sending_tail b half flags (dyed_of b) C₁ start stop full (n := s) (by omega)
    (by rw [tail_height]; exact (hs s le_rfl (by omega)).1)
  subst half
  have ln := sending_long b (R₁ o (by linarith) (by linarith)) start stop full (end_on j.s false).1 (by omega) (hs s le_rfl (by omega)).2
    (by rw [← tail_height]; exact top)
  have big := big_age P.fund
  have eK : linkAt j.s = j.s.U-2*j.s.Q := rfl
  have whole₁ : ∀ i, N₁ ≤ i+4000*(j.s.Q*highN j.s) → i ≤ N₁ → whole j o a i := fun i _ iN =>
    whole_of_cohort (b.strip.rows _ ⟨(le_self_add.trans start).trans (date_le.mpr (Nat.zero_le i)),(date_le.mpr iN).trans stop⟩).cohort
  obtain ⟨e,e0,e2,gone⟩ := P.old_gone R.arms dry l wide whole₁ (by omega) (k := (0:ℤ)) (by omega) (by omega)
    (by rw [← tail_row]; omega) K room
  have late' : m₀+6*highN j.s+2 < s := by
    by_contra! c
    exact absurd (early (date a s) (((le_self_add.trans start).trans (date_le.mpr (Nat.zero_le s)))) (date_le.mpr c)) (not_le.mpr (hs s le_rfl (by omega)).1)
  have hush := right_hush L cell R₁ (m₀ := m₀) (by omega) roots west
  obtain ⟨c,c0,c1,cap,st⟩ := Clean.arm_stands (D := false) (z := pt j o (-(j.s.Q:ℤ))) (s := s) (N₁ := N₁) (e := e) init G low high
    (from₀.trans (date_le.mpr ms.le)) to₀ P R.arms dry l K wide (by simp [sign]) tame (by omega) C dr back warm size O
    (fun z' ne near => by
      have h := abs_lt.mp near
      rw [zo] at h
      exact R z' (by linarith [h.1]) (by linarith [h.2]))
    (by omega) (fun q x y => F q x (by omega)) ln
    (fun z' ne near i si iN => clear i (by omega) iN z' ne near)
    roots hush top e0
    (fun n x y rt => by
      rw [tail_row]
      have p0 : Ext.spot j (endOf j o false) false ((0:ℕ):ℤ) = pt j o 0 := by
        show pt j (pt j o 0) (-1*((0:ℕ):ℤ)) = _
        unfold pt; push_cast; ring
      refine gone n x y _ ⟨?_,?_⟩
      · have := rt.1; rw [p0] at this; exact this
      · have := rt.2; rw [p0] at this; exact this)
    (by omega)
  exact ⟨c,c0,c1,cap,st⟩

end sends
end
end Gacs.Paper.SteadyBirth
