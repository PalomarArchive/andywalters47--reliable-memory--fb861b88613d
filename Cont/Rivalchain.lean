module

public import Cont.Rivalfill
public import Cont.Leftsend

/-! **The full arm of the rival.** Once the last pitch holds a growth cell too, the arm of the rival is a full chain. It lasts as long as
its root is not near the last ages: from outside no order and no member offer comes, though a row may stand less than one cell beside
the body it covers.

WARNING: with `L`, as in `Leftland`: about a machine with the candidate rules R1-R3, not about the present one. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open Gacs.Paper.Frontier.WorkBand Stage.Ballot
open scoped Classical ENNReal
noncomputable section

variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {o y u : ℤ} {a N m₀ N₁ n i₀ s : ℕ} {a₁ b₁ t q lo lo' hi : Time}

/-- **No member offer from the right to the last pitch** of a body, if a cell stands there. -/
theorem Rivalbases.last (V : Rivalbases j u a N m₀ N₁) (L : Law j.s j.M) (cell : L.cell = j.cell) {q : Time}
    (warm : j.M.P.upper < date a m₀) (q0 : date a m₀+2*j.s.high ≤ q) (qN : q ≤ date a N₁)
    (safe : ∀ y, u ≤ y → y < u+(j.s.Q:ℤ)*j.s.B+j.s.B → ∀ q, date a m₀ ≤ q → q ≤ date a N₁ → guard j.M j.h y q true)
    (on : j.M.L.present (j.h (u+((j.s.Q:ℤ)-1)*j.s.B) q)) :
    openTo L j.h (u+((j.s.Q:ℤ)-1)*j.s.B) true q := by
  have B0 : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have two := (stages j.s).1
  have up : j.M.P.upper = j.s.high := rfl
  have eQ : ((j.s.Q:ℤ)-1)*j.s.B = (j.s.Q:ℤ)*j.s.B-j.s.B := by ring
  have Q1 : (1:ℤ)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) B0.le
  have look (y : ℤ) (q : Time) : L.look j.h y q = j.readControl y q := by unfold Law.look; rw [cell]; rfl
  obtain ⟨b,hb⟩ : ∃ b, b+2*j.s.high = q := ⟨q-2*j.s.high,tsub_add_cancel_of_le (le_add_self.trans q0)⟩
  have b0 : date a m₀ ≤ b := by rw [← hb] at q0; exact le_of_add_le_add_right q0
  refine openTo_of fun r n see => ?_
  simp only [Ten.nearSide,ite_true] at n
  change _ < r ∧ r < _+2*(j.s.B:ℤ) at n
  have g : ∀ τ, b ≤ τ → τ ≤ q → guard j.M j.h r τ true := fun τ l u => safe r (by linarith) (by linarith) τ (b0.trans l) (u.trans qN)
  refine L.wishes_at (a₀ := b) (a := q) (t := q) j.ok.2 j.ground.regular (by rw [up,hb]) g (fun σ l u born => ?_)
    (fun e l eq one => ⟨?_,fun h => Bool.noConfusion h⟩) le_rfl le_rfl see.1
  · have w := stage_word (warm.trans_le (b0.trans l.le)) (g σ l.le u) born
    have : (L.at' j.h r σ).wish (!true) = .latent := by unfold Law.at'; rw [cell]; exact w.2.2.1 _
    rw [this]; unfold mild; decide
  · rw [look]
    obtain ⟨i,i0,i1,i2,same⟩ := at_floor (j := j) (b0.trans l.le)
    have iN : i ≤ N₁ := date_le.mp (i1.trans (eq.trans qN))
    rw [read_same same]
    intro an
    have an' : announces (j.readControl r (date a i)) false := an
    obtain ⟨k,k0,kQ,c,ep,ad⟩ := claim_of an'.1.2.1
    rcases eq_or_lt_of_le k0 with rz|k1
    · exact end_quiet (dir := false) an'.1.2.1 (ad.trans rz.symm) an'
    have kB : (1:ℤ)*j.s.B ≤ k*j.s.B := mul_le_mul_of_nonneg_right (by omega) B0.le
    have kB' : k*(j.s.B:ℤ) ≤ ((j.s.Q:ℤ)-1)*j.s.B := mul_le_mul_of_nonneg_right (by omega) B0.le
    rcases le_or_gt (u+j.s.B) (r-k*j.s.B) with h2|h2
    · exact V.right _ h2 (by linarith) i i0 iN k c
    have h1 : u < r-k*j.s.B := by linarith
    rcases V.tidy _ h1.le h2 i i0 iN with F|K
    · have p0 : pt j (r-k*j.s.B) ((j.s.Q:ℤ)-1) = r-k*j.s.B+((j.s.Q:ℤ)-1)*j.s.B := by unfold pt; ring
      have same' := full_room (k := (j.s.Q:ℤ)-1) F i1 i2 eq (by rw [← hb]; gcongr) on (by omega) (by omega) (by rw [p0,abs_lt]; constructor <;> linarith)
      rw [p0] at same'
      linarith
    · rw [← ep] at an'
      exact (V.clean _ h1.le h2).kept_quiet (iN.trans V.le) c (by simp [edge]; omega) (by simp [edge]; omega) K an'

/-- An open side makes no member offer. -/
theorem openTo.quiet {p : Design} {d : ℝ} {j : Stage p d} {L : Law j.s j.M} (cell : L.cell = j.cell) {y : ℤ} {k : Bool} {q : Time} (h : openTo L j.h y k q) :
    ¬Seventeen.offer (read (j.readControl y q)) k := by
  have look : L.look j.h y q = j.readControl y q := by unfold Law.look; rw [cell]; rfl
  unfold openTo at h
  rw [look] at h
  intro of
  have m : ((j.readControl y q).side k).2.kind = .member := of.1.1
  have wm : (Control.actor ((j.readControl y q).side k)).wish (!k) = .member := of.2.1
  rcases h with v|v
  · exact Kind.noConfusion (m.symm.trans v)
  · rw [wm] at v; exact not_mild_member _ v

namespace Rivalsite
variable (S : Rivalsite j o a N m₀ N₁ lo)
include S

/-- **The arm is a full chain** at a date where all its pitches lead and its root is in or past the growth ages. -/
theorem chain (L : Law j.s j.M) (cell : L.cell = j.cell) (root : limbRoot j (pt j o j.s.Q) a true n) (i0 : i₀ ≤ n) (n0 : m₀ ≤ n) (nN : n ≤ N)
    (off : ∀ m : ℕ, 1 ≤ m → m ≤ j.s.Q → (j.data (rootAt j o+(m:ℤ)*j.s.B) (date a i₀)).kind ≠ .growth true)
    (Le : Leads' L j.h (rootAt j o) true (endAddr j.s true) a₁ (j.s.Q-1) b₁ t) (l : b₁ ≤ date a n) (r : date a n ≤ t)
    (high : growAt j.s < limbAge j (pt j o j.s.Q) a true 0 n)
    (tip : (j.data (o+2*((j.s.Q:ℤ)*j.s.B)-j.s.B) (date a n)).kind = .growth true ∧
      siblings (j.data (o+2*((j.s.Q:ℤ)*j.s.B)-j.s.B) (date a n)).core.val (j.data (pitchAt j.M (rootAt j o) true (j.s.Q-1)) (date a n)).core.val false) :
    limbFull j (pt j o j.s.Q) a true n ∧ limbTouch j (pt j o j.s.Q) a true 0 n := by
  have B := wide_body j
  have two := (stages j.s).1
  have rt := rootAt_eq (j := j) (o := o)
  have data_eq : ∀ y q, L.at' j.h y q = j.data y q := fun y q => by unfold Law.at' Stage.data; rw [cell]
  have pa : ∀ m : ℕ, pitchAt j.M (rootAt j o) true m = rootAt j o+m*j.s.B := fun m => by unfold pitchAt; simp only [ite_true]; rfl
  have zo : pt j o j.s.Q = o+(j.s.Q:ℤ)*j.s.B := rfl
  have pQ : pitchAt j.M (rootAt j o) true (j.s.Q-1+1) = o+2*((j.s.Q:ℤ)*j.s.B)-j.s.B := by
    rw [pitch_eq]; push_cast [Nat.cast_sub (show 1 ≤ j.s.Q by omega)]; ring
  have A : ∀ m, m+1 ≤ j.s.Q → (j.data (pitchAt j.M (rootAt j o) true (m+1)) (date a n)).kind = .growth true ∧
      siblings (j.data (pitchAt j.M (rootAt j o) true (m+1)) (date a n)).core.val (j.data (pitchAt j.M (rootAt j o) true m) (date a n)).core.val false := by
    intro m mQ
    rcases Nat.eq_or_lt_of_le mQ with e|h
    · obtain rfl : m = j.s.Q-1 := by omega
      rw [pQ]; exact tip
    · have h := (Le.chain m (by omega) (date a n) l r).2
      rw [data_eq,data_eq] at h
      exact h
  have arms : ∀ m, 1 ≤ m → m ≤ j.s.Q → limbArm j (pt j o j.s.Q) a true m n := by
    intro m m1 mQ
    have a1 := A (m-1) (by omega)
    rw [show m-1+1 = m by omega,pa,← limb_pos] at a1
    have h1 : (1:ℤ)*j.s.B ≤ (m:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast m1) B.1.le
    have hQ : (m:ℤ)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast mQ) B.1.le
    have pe := limb_pos (j := j) (o := o) m
    refine ⟨a1.1,?_,?_⟩
    · obtain ⟨m',_,_,ey,sp,on⟩ := S.arm_own (y := pt j (pt j o j.s.Q) (pit j true m)) (by rw [pe,rt]; linarith) (by rw [pe,rt]; linarith) n0 nN (.inr a1.1)
      have mm : (m:ℤ) = m' := by
        rw [pe] at ey
        have : (m:ℤ)*(j.s.B:ℤ) = m'*j.s.B := by linarith
        exact mul_right_cancel₀ B.1.ne' this
      have ad := on.2
      rw [sp,← mm] at ad
      unfold away at ad
      simp only [ite_true] at ad
      change ((j.data (pt j (pt j o j.s.Q) (pit j true m)) (date a n)).repair.addr.val:ℤ) = _
      simp only [pit,sign,ite_true]
      have ad' : ((j.data (pt j (pt j o j.s.Q) (pit j true m)) (date a n)).repair.addr.val:ℤ)-((j.s.Q:ℤ)-1) = m := ad
      simp only [pit,ite_true] at ad'
      linarith
    · have s0 : Ext.Site j (pt j (pt j o j.s.Q) (pit j true m)) a N := by
        obtain ⟨k0,kQ⟩ := pit_body (j := j) (D := true) m1 mQ
        exact S.sites (by rw [zo]) (by rw [zo]; linarith [B.1,B.2.1,B.2.2]) _ (abs_le.mpr ⟨by omega,by omega⟩)
      exact grown_age s0 i0 nN (by have h := off m m1 mQ; rwa [← limb_pos] at h) a1.1
  have sibs : ∀ m, m+1 ≤ j.s.Q → siblings (limb j (pt j o j.s.Q) a true m n) (limb j (pt j o j.s.Q) a true (m+1) n) true := by
    intro m mQ
    have h := (A m mQ).2
    rw [pa,pa,← limb_pos,← limb_pos] at h
    exact Thirteen.swap _ _ false h
  have good : ∀ m, m ≤ j.s.Q → limbGood j (pt j o j.s.Q) a true m n := fun m mQ => by
    rcases Nat.eq_zero_or_pos m with rfl|h
    · exact .inl ⟨rfl,root⟩
    · exact .inr ⟨h,arms m h mQ⟩
  have t0 := limb_touch (good 0 (by omega)) (good 1 (by omega)) (by omega) (sibs 0 (by omega))
  refine ⟨⟨arms,fun m m1 mQ => limb_touch (good m (by omega)) (good _ mQ) ?_ (sibs m mQ),fun _ => t0⟩,t0⟩
  exact Nat.zero_lt_of_lt (arms m m1 (by omega)).2.2

/-- **What the full arm needs from outside.** -/
theorem outside (L : Law j.s j.M) (cell : L.cell = j.cell) (size : N ≤ 5000000000000000*(j.s.Q*lowN j.s)) (n0 : m₀+2*highN j.s ≤ n) (nN : n ≤ N₁)
    (root : limbRoot j (pt j o j.s.Q) a true n) : Outside j (pt j o j.s.Q) a true n := by
  have B := wide_body j
  have two := (stages j.s).1
  have rt := rootAt_eq (j := j) (o := o)
  have ez : pt j o j.s.Q = pt j o (sign true*j.s.Q) := by simp [sign]
  have zo : pt j o j.s.Q = o+(j.s.Q:ℤ)*j.s.B := rfl
  have nn := nN.trans S.bases.le
  have calm := S.calm
  have C : Clean j (pt j o j.s.Q) a N := S.bases.clean _ (by rw [zo]) (by rw [zo]; linarith [B.1])
  have late : date a m₀+2*j.s.high ≤ date a n := by
    refine le_trans (le_of_eq ?_) (date_le.mpr n0)
    rw [date_add,Nat.cast_mul,high_cast]; norm_num
  refine ⟨fun _ _ => root,fun F => root_offer root.1 root.2.1 ?_,fun F => ?_,fun _ m m1 mQ x dir f => grow_ext x.1 dir f,
    fun m _ _ x => S.own.limb_plain S.land.arms S.dry S.l₀ S.K S.wide ez (by omega) nn x,
    fun m m1 mQ x => S.own.limb_unspent S.land.arms S.dry S.l₀ S.K S.wide ez C size (by omega) nn m1 mQ x⟩
  · rw [(F.arms 1 le_rfl (by omega)).1]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩
  · have e : pt j (pt j o j.s.Q) (pit j true j.s.Q) = o+(j.s.Q:ℤ)*j.s.B+((j.s.Q:ℤ)-1)*j.s.B := by
      rw [zo]; simp only [pit,ite_true]; rfl
    have on : j.M.L.present (j.h (pt j (pt j o j.s.Q) (pit j true j.s.Q)) (date a n)) := by
      refine (L.present _).mpr fun h => ?_
      rw [cell] at h
      exact Kind.noConfusion ((show (j.cell (j.h (pt j (pt j o j.s.Q) (pit j true j.s.Q)) (date a n))).2.kind = .growth true from
        (F.arms j.s.Q (by omega) le_rfl).1).symm.trans h)
    refine openTo.quiet cell ?_
    rw [e] at on ⊢
    exact S.bases.last L cell S.warm late (date_le.mpr nN)
      (fun y y0 y1 q l u => S.safe (by rw [rt]; linarith [B.1]) (by linarith [B.1]) q ((date_le.mpr (Nat.zero_le _)).trans l) (u.trans (date_le.mpr S.bases.le))) on

/-- **The full arm lasts** while the age of the root is at most M, away from the last ages. -/
theorem lasts (L : Law j.s j.M) (cell : L.cell = j.cell) (size : N ≤ 5000000000000000*(j.s.Q*lowN j.s)) (s0 : m₀+2*highN j.s ≤ s) {M : ℕ}
    (full : ∀ q, s ≤ q → q ≤ s+2*highN j.s → limbFull j (pt j o j.s.Q) a true q) (MU : M+1 ≤ linkAt j.s) (first : limbTouch j (pt j o j.s.Q) a true 0 s)
    (roots : ∀ q, s ≤ q → q ≤ n → limbRoot j (pt j o j.s.Q) a true q) (ages : ∀ q, s ≤ q → q ≤ n → limbAge j (pt j o j.s.Q) a true 0 q ≤ M)
    (nN : n ≤ N₁) : ∀ q, s ≤ q → q ≤ n → limbFull j (pt j o j.s.Q) a true q := by
  have B := wide_body j
  have two := (stages j.s).1
  have zo : pt j o j.s.Q = o+(j.s.Q:ℤ)*j.s.B := rfl
  have calm := S.calm
  have H := highN_pos j
  have nn := nN.trans S.bases.le
  have C : Clean j (pt j o j.s.Q) a N := S.bases.clean _ (by rw [zo]) (by rw [zo]; linarith [B.1])
  have lk : linkAt j.s+400 ≤ j.s.U := (link_room S.own.fund).1
  have w := C.warm
  have down : ∀ q, limbFull j (pt j o j.s.Q) a true q → ∀ m, 1 ≤ m → m ≤ j.s.Q → limbAge j (pt j o j.s.Q) a true m q ≤ limbAge j (pt j o j.s.Q) a true 1 q := by
    intro q F m m1
    induction m, m1 using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ m m1 ih => exact fun mQ => (F.links m m1 mQ).1.trans (ih (by omega))
  intro q sq
  have key : ∀ q, s ≤ q → q ≤ n → limbFull j (pt j o j.s.Q) a true q ∧ limbAge j (pt j o j.s.Q) a true 1 q ≤ M := by
    intro q
    induction q using Nat.strong_induction_on with
    | _ q ih =>
      intro sq qn
      have F : limbFull j (pt j o j.s.Q) a true q := by
        refine C.arm_lasts (by omega) full sq (by omega) (fun i si iq _ => S.outside L cell size (by omega) (by omega) (roots i si (by omega))) ?_
        intro m m1 mQ i si iq
        obtain ⟨F,h⟩ := ih i iq si (by omega)
        have := down i F m m1 mQ
        omega
      refine ⟨F,?_⟩
      have top := ages q sq qn
      rcases Nat.eq_or_lt_of_le sq with e|h
      · subst e
        exact first.1.trans top
      obtain ⟨r,rfl⟩ : ∃ r, q = r+1 := ⟨q-1,by omega⟩
      obtain ⟨F',h'⟩ := ih r (by omega) (by omega) (by omega)
      have lv : (limb j (pt j o j.s.Q) a true 1 (r+1)).kind.live := by
        rw [(F.arms 1 le_rfl (by omega)).1]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩
      have st := (C.limb_step (D := true) (m := 1) (by omega) (by omega) (by omega) (.inr ⟨le_rfl,F'.arms 1 le_rfl (by omega)⟩) lv (by omega)).2.2.2
      have low : limbAge j (pt j o j.s.Q) a true 1 (r+1) ≤ linkAt j.s := by rcases st with e|⟨e,_⟩ <;> omega
      exact (F.root low).1.trans top
  exact fun qn => (key q sq qn).1

end Rivalsite
end
end Gacs.Paper.SteadyBirth
