module

public import Bind22.WallCalm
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

/-! Ages in a band at an end of the row, after dawn. If every member of the band is near a safe age during the
dwell before dawn, every member stays near one until dusk55: a member either stood a dwell before, or was born
from a neighbour in the row, and within one dwell such births run in one direction only. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen Support
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n : ℕ} {a b c g o s t u v w x z E T : Time}
  {e : j.RecoveryWindow} {r : Rims j.s} {dir side : Bool}

/-- The age A is at most n steps on the circle from an age more than 4Q below U. -/
def Safe_w (s : Level) (n A : ℕ) : Prop := ∃ base, base+4*s.Q < s.U ∧ round s.U n base A

theorem Safe_w.step {s : Level} {A B : ℕ} (h : Safe_w s n A) (hA : A < s.U) (hB : B < s.U) (r : round s.U m A B) :
    Safe_w s (n+m) B := by
  obtain ⟨base,hb,rr⟩ := h
  exact ⟨base,hb,rr.trans (by omega) hA hB r⟩

theorem Safe_w.mono {s : Level} {A : ℕ} (h : Safe_w s n A) (nm : n ≤ m) : Safe_w s m A := by
  obtain ⟨base,hb,rr⟩ := h
  exact ⟨base,hb,rr.mono nm⟩

theorem Safe_w.off {s : Level} {A : ℕ} (h : Safe_w s n A) (small : n < 2*s.Q) : A ≠ s.U-2*s.Q := by
  obtain ⟨base,hb,rr⟩ := h
  unfold round at rr
  omega

section
variable (q : e.Urgent i v c b)
include q

/-- A member of a pitch at two dates at most two dwells apart was one in between. -/
theorem Urgent.conv {α β : Time} (on : k < j.s.Q) (lo : v+45561*j.s.high ≤ α) (l : α ≤ β)
    (short : β ≤ α+2*j.s.high) (hi : β ≤ v+60000000*j.s.high)
    (first : member j.A (Seventeen.baseAt j.A e.y k) α) (last : member j.A (Seventeen.baseAt j.A e.y k) β) :
    ∀ w ∈ Set.Icc α β, member j.A (Seventeen.baseAt j.A e.y k) w := by
  have test := q.early_tests on hi
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  exact still_member (j:=j) (x:=Seventeen.baseAt j.A e.y k) (E:=v+45560*j.s.high) (α:=α) (β:=β)
    (by
      refine le_trans ?_ le_add_self
      exact le_mul_of_one_le_left zero_le (by norm_num))
    (by
      refine le_trans (le_of_eq ?_) lo
      change v+45560*j.s.high+j.s.high = _
      ring)
    (fun w h => test.check (.inl rfl) h.1 h.2)
    (fun s w h => test.check (.inr ⟨s,rfl⟩) h.1 h.2) first l
    (short.trans_lt (add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) pos) _)) last

end

section
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (clear : e.nearClear r) (seen : e.planted r c (dusk55 j v)) (Td : T ≤ dusk55 j v)
  (clean : j.Swept e.y r (eve_w j v) T)
  {lo hi W D n₀ : ℕ} {Tc : Time}
include q f init big clear seen Td clean

/-- Within the dwell after Tc: a member that stood at Tc, or was born since from the side `dir`, is safe, with
seven more steps for each pitch between it and the end of the range on that side. -/
theorem Urgent.lineage (hiQ : hi < j.s.Q) (endL : lo = 0 ∨ flank (j:=j) r lo)
    (endR : hi+1 = j.s.Q ∨ flank (j:=j) r hi) (c0 : dawn j v ≤ Tc) (TcT : Tc ≤ T)
    (J : ∀ k, lo ≤ k → k ≤ hi → member j.A (Seventeen.baseAt j.A e.y k) Tc →
      Safe_w j.s D (spot j (Seventeen.baseAt j.A e.y k) Tc).age.on) (dir : Bool) :
    ∀ n k s, lo ≤ k → k ≤ hi → (if dir then hi ≤ k+n else k ≤ lo+n) → Tc ≤ s → s ≤ Tc+j.s.high → s ≤ T →
      member j.A (Seventeen.baseAt j.A e.y k) s →
      (member j.A (Seventeen.baseAt j.A e.y k) Tc ∨
        ∃ u x, Tc < x ∧ Restored j.A (Seventeen.baseAt j.A e.y k) dir u x s) →
      Safe_w j.s (D+6+7*n) (spot j (Seventeen.baseAt j.A e.y k) s).age.on := by
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have wide (z : Time) : z+j.s.high ≤ z+2*j.s.high := by
    rw [two_mul,←add_assoc]; exact le_self_add
  have base60 : v+45560*j.s.high ≤ Tc := (stride (by norm_num) v).trans c0
  have base61 : v+45561*j.s.high ≤ Tc := (stride (by norm_num) v).trans c0
  have base63 : v+45563*j.s.high ≤ Tc := (stride (by norm_num) v).trans c0
  have Tcd := TcT.trans Td
  have core : ∀ m, (∀ k s, lo ≤ k → k ≤ hi → (if dir then hi+1 ≤ k+m else k+1 ≤ lo+m) → Tc ≤ s →
      s ≤ Tc+j.s.high → s ≤ T → member j.A (Seventeen.baseAt j.A e.y k) s →
      (member j.A (Seventeen.baseAt j.A e.y k) Tc ∨
        ∃ u x, Tc < x ∧ Restored j.A (Seventeen.baseAt j.A e.y k) dir u x s) →
      Safe_w j.s (D+6+7*(m-1)) (spot j (Seventeen.baseAt j.A e.y k) s).age.on) →
      ∀ k s, lo ≤ k → k ≤ hi → (if dir then hi ≤ k+m else k ≤ lo+m) → Tc ≤ s →
      s ≤ Tc+j.s.high → s ≤ T → member j.A (Seventeen.baseAt j.A e.y k) s →
      (member j.A (Seventeen.baseAt j.A e.y k) Tc ∨
        ∃ u x, Tc < x ∧ Restored j.A (Seventeen.baseAt j.A e.y k) dir u x s) →
      Safe_w j.s (D+6+7*m) (spot j (Seventeen.baseAt j.A e.y k) s).age.on := by
    intro m IH k s kl kh meas Tcs sT1 sT mem alt
    have on : k < j.s.Q := by omega
    have sd := sT.trans Td
    have s6 := sd.trans (dusk_room55 j v)
    have S := q.steady_row on s6
    by_cases m0 : member j.A (Seventeen.baseAt j.A e.y k) Tc
    · have r6 := S Tc ⟨base63,Tcs⟩ s ⟨base63.trans Tcs,le_rfl⟩ Tcs
        (sT1.trans (wide Tc)) m0 mem
      exact ((J k kl kh m0).step (on_lt (spot j _ Tc).age) (on_lt (spot j _ s).age) r6).mono (by omega)
    obtain ⟨u,x,Tx,born⟩ := alt.resolve_left m0
    have xs := born.ordered
    have ux := born.before
    have new : member j.A (Seventeen.baseAt j.A e.y k) x := born.held x ⟨le_rfl,xs⟩
    have test := q.early_tests on s6
    obtain ⟨prun,meet⟩ := born.parent j.ground (j.protocol f) test (base60.trans_lt Tx) xs
    have off : onward j.s k dir :=
      q.grant_onward_w f clear (held_of_planted seen) Td clean on ((eve_dawn_w j v).trans (c0.trans Tx.le)) (xs.trans sT) new
        (born.inward_w j.ground (j.protocol f) test (base60.trans_lt Tx) xs)
    have on' := walk_on_w on off
    rw [beside_walk_w off] at prun meet
    have inside : if dir then k < hi else lo < k := by
      by_contra no
      cases dir
      · simp only [Bool.false_eq_true,ite_false,not_lt] at no
        obtain rfl : k = lo := by omega
        rcases endL with z|fl
        · simp only [onward,Bool.false_eq_true,ite_false] at off
          omega
        exact m0 (q.outer55 seen fl.1 fl.2 c0 Tcd)
      simp only [ite_true,not_lt] at no
      obtain rfl : k = hi := by omega
      rcases endR with z|fl
      · simp only [onward,ite_true] at off
        omega
      exact m0 (q.outer55 seen fl.1 fl.2 c0 Tcd)
    have dl : lo ≤ Support.walk dir k 1 ∧ Support.walk dir k 1 ≤ hi ∧
        (if dir then hi+1 ≤ Support.walk dir k 1+m else Support.walk dir k 1+1 ≤ lo+m) ∧ 1 ≤ m := by
      cases dir <;> simp only [Support.walk,Bool.false_eq_true,ite_false,ite_true] at inside meas ⊢ <;> omega
    have dx : member j.A (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) x := prun.live x ⟨ux.le,le_rfl⟩
    have sib : siblings (spot j (Seventeen.baseAt j.A e.y k) x)
      (spot j (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) x) dir := meet
    have r1 : round j.s.U 1 (spot j (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) x).age.on
        (spot j (Seventeen.baseAt j.A e.y k) x).age.on := by
      have near₀ := Stage.near_on (sibling_offset sib)
      unfold round; omega
    have xT1 : x ≤ Tc+j.s.high := xs.trans sT1
    have x6 : x ≤ v+60000000*j.s.high := xs.trans s6
    have r6 := S x ⟨base63.trans Tx.le,xs⟩ s ⟨base63.trans Tcs,le_rfl⟩ xs
      (sT1.trans ((add_le_add_left Tx.le _).trans (wide x))) new mem
    have dsafe : Safe_w j.s (D+6+7*(m-1))
        (spot j (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) x).age.on := by
      refine IH _ x dl.1 dl.2.1 dl.2.2.1 Tx.le xT1 (xs.trans sT) dx ?_
      by_cases md : member j.A (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) Tc
      · exact .inl md
      right
      obtain ⟨dir',u',x',Tx',x'x,born',-,-,-⟩ := reborn f (q.early_tests on' x6)
        (q.old_young55 f init big on' (xs.trans sd)) dx base60 Tx.le md
      by_cases same : dir' = dir
      · subst same
        exact ⟨u',x',Tx',born'⟩
      exfalso
      have flip : dir' = !dir := by cases dir <;> cases dir' <;> simp_all
      subst flip
      obtain ⟨prun',-⟩ := born'.parent j.ground (j.protocol f) (q.early_tests on' x6) (base60.trans_lt Tx') x'x
      have back : onward j.s (Support.walk dir k 1) (!dir) ∧ Support.walk (!dir) (Support.walk dir k 1) 1 = k := by
        cases dir <;> simp only [onward,Support.walk,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,
          ite_true] at off ⊢ <;> omega
      rw [beside_walk_w back.1,back.2] at prun'
      have kx' : member j.A (Seventeen.baseAt j.A e.y k) x' := prun'.live x' ⟨born'.before.le,le_rfl⟩
      have latent := (born.born.issued new (j.protocol f).heal).1
      have away : ∀ z ∈ Set.Ico u x, ¬member j.A (Seventeen.baseAt j.A e.y k) z := by
        intro z hz mz
        have same := born.born.2.2.2 z hz
        unfold member at mz
        rw [same,latent] at mz
        exact Kind.noConfusion mz
      have new' : member j.A (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) x' :=
        born'.held x' ⟨le_rfl,x'x⟩
      have latent' := (born'.born.issued new' (j.protocol f).heal).1
      have away' : ∀ z ∈ Set.Ico u' x', ¬member j.A (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) z := by
        intro z hz mz
        have same := born'.born.2.2.2 z hz
        unfold member at mz
        rw [same,latent'] at mz
        exact Kind.noConfusion mz
      have lt : x' < x := by
        by_contra ge
        obtain rfl : x' = x := le_antisymm x'x (not_lt.mp ge)
        exact away' (max u u') ⟨le_max_right _ _,max_lt ux born'.before⟩
          (prun.live _ ⟨le_max_left _ _,(max_lt ux born'.before).le⟩)
      have all := q.conv on (base61.trans Tx'.le) lt.le
        (xT1.trans ((add_le_add_left Tx'.le _).trans (wide x'))) x6 kx' new
      exact away (max x' u) ⟨le_max_right _ _,max_lt lt ux⟩ (all _ ⟨le_max_left _ _,(max_lt lt ux).le⟩)
    exact ((dsafe.step (on_lt (spot j _ x).age) (on_lt (spot j _ x).age) r1).step (on_lt (spot j _ x).age)
      (on_lt (spot j _ s).age) r6).mono (by omega)
  intro n
  induction n with
  | zero =>
    refine core 0 ?_
    intro k s kl kh meas
    cases dir <;> simp only [Bool.false_eq_true,ite_false,ite_true] at meas <;> omega
  | succ n ih =>
    refine core (n+1) ?_
    intro k s kl kh meas
    refine ih k s kl kh ?_
    cases dir <;> simp only [Bool.false_eq_true,ite_false,ite_true] at meas ⊢ <;> omega

/-- One dwell: if the members at Tc are safe, so are those of the next dwell, with 6+7W more steps. -/
theorem Urgent.wall_slab (hiQ : hi < j.s.Q) (endL : lo = 0 ∨ flank (j:=j) r lo)
    (endR : hi+1 = j.s.Q ∨ flank (j:=j) r hi) (span : hi ≤ lo+W) (c0 : dawn j v ≤ Tc)
    (J : ∀ k, lo ≤ k → k ≤ hi → member j.A (Seventeen.baseAt j.A e.y k) Tc →
      Safe_w j.s D (spot j (Seventeen.baseAt j.A e.y k) Tc).age.on)
    (kl : lo ≤ k) (kh : k ≤ hi) (Tcs : Tc ≤ s) (sT1 : s ≤ Tc+j.s.high) (sT : s ≤ T)
    (mem : member j.A (Seventeen.baseAt j.A e.y k) s) :
    Safe_w j.s (D+6+7*W) (spot j (Seventeen.baseAt j.A e.y k) s).age.on := by
  have on : k < j.s.Q := by omega
  have TcT := Tcs.trans sT
  have base60 : v+45560*j.s.high ≤ Tc := (stride (by norm_num) v).trans c0
  by_cases m0 : member j.A (Seventeen.baseAt j.A e.y k) Tc
  · exact q.lineage f init big clear seen Td clean hiQ endL endR c0 TcT J false W k s kl kh
      (by simp only [Bool.false_eq_true,ite_false]; omega) Tcs sT1 sT mem (.inl m0)
  obtain ⟨dir,u,x,Tx,-,born,-,-,-⟩ := reborn f (q.early_tests on ((sT.trans Td).trans (dusk_room55 j v)))
    (q.old_young55 f init big on (sT.trans Td)) mem base60 Tcs m0
  exact q.lineage f init big clear seen Td clean hiQ endL endR c0 TcT J dir W k s kl kh
    (by cases dir <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega) Tcs sT1 sT mem
    (.inr ⟨u,x,Tx,born⟩)

/-- From dawn on, dwell by dwell. -/
theorem Urgent.wall_safe (hiQ : hi < j.s.Q) (endL : lo = 0 ∨ flank (j:=j) r lo)
    (endR : hi+1 = j.s.Q ∨ flank (j:=j) r hi) (span : hi ≤ lo+W)
    (seed : ∀ k, lo ≤ k → k ≤ hi → member j.A (Seventeen.baseAt j.A e.y k) (dawn j v) →
      Safe_w j.s n₀ (spot j (Seventeen.baseAt j.A e.y k) (dawn j v)).age.on) :
    ∀ N : ℕ, ∀ k y, lo ≤ k → k ≤ hi → dawn j v ≤ y → y ≤ dawn j v+(N:Time)*j.s.high → y ≤ T →
      member j.A (Seventeen.baseAt j.A e.y k) y →
      Safe_w j.s (n₀+(6+7*W)*N) (spot j (Seventeen.baseAt j.A e.y k) y).age.on := by
  intro N
  induction N with
  | zero =>
    intro k y kl kh y₀ y₁ _ mem
    rw [Nat.cast_zero,zero_mul,add_zero] at y₁
    obtain rfl : y = dawn j v := le_antisymm y₁ y₀
    exact (seed k kl kh mem).mono (by omega)
  | succ N ih =>
    intro k y kl kh y₀ y₁ yT mem
    by_cases early : y ≤ dawn j v+(N:Time)*j.s.high
    · exact (ih k y kl kh y₀ early yT mem).mono (by
        rw [Nat.mul_succ]; omega)
    have late := (lt_of_not_ge early).le
    have := q.wall_slab f init big clear seen Td clean hiQ endL endR span (Tc:=dawn j v+(N:Time)*j.s.high)
      le_self_add (fun k kl kh m => ih k _ kl kh le_self_add le_rfl (late.trans yT) m) kl kh late
      (by rw [Nat.cast_succ,add_one_mul,←add_assoc] at y₁; exact y₁) yT mem
    exact this.mono (by rw [Nat.mul_succ]; omega)

end

section
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (clear : e.nearClear r) (seen : e.planted r c (dusk55 j v)) (Td : T ≤ dusk55 j v)
  (clean : j.Swept e.y r (eve_w j v) T) {n₀ : ℕ}
include q clear seen

/-- A flank member at dawn has a safe age. -/
theorem Urgent.lip_safe (fl : flank (j:=j) r k) :
    Safe_w j.s n₀ (spot j (Seventeen.baseAt j.A e.y k) (dawn j v)).age.on := by
  have late : c ≤ dawn j v := le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
    (le_self_add.trans (dawn_late j v))))
  have six : dawn j v ≤ v+60000000*j.s.high := stride (by norm_num) v
  have young := q.near_age clear fl ⟨late,six.trans q.room.le⟩ six
    (fun n o w y => seen n o w ⟨y.1,y.2.trans (stride (by norm_num) v)⟩)
  change (spot j (Seventeen.baseAt j.A e.y k) (dawn j v)).age.on+4*j.s.Q < j.s.U at young
  exact ⟨_,young,.inl ⟨by omega,by omega⟩⟩
end

section
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (clear : e.nearClear r) (seen : e.planted r c (dusk55 j v)) (Td : T ≤ dusk55 j v)
  (clean : j.Swept e.y r (eve_w j v) T)
  (gd : dawn j v+j.s.high ≤ g)
  (old : ∀ k t w, r.L ≤ k → k < r.R → g < w → w ≤ T → e.original v k w →
    PhysicalRead j.A (Seventeen.baseAt j.A e.y k) t w → ¬e.centreOrder k t)
  (lends : j.Lends) (gs : g+133*j.s.high ≤ s) (ET : E+40*j.s.high ≤ T) {n₀ : ℕ}
include q f init big clear seen Td clean gd old lends gs ET

/-- The charge for the losses of a band that reaches the right end of the row, from the ages of its members at
dawn. -/
theorem Urgent.wall_right' (hR : r.R = j.s.Q) (LR : r.L < r.R) (size : r.R ≤ r.L+42) (roomL : 22 ≤ r.L)
    (_ : n₀ ≤ 1000000000)
    (_ : ∀ k, r.L ≤ k → k < r.R → member j.A (Seventeen.baseAt j.A e.y k) (dawn j v) →
      Safe_w j.s n₀ (spot j (Seventeen.baseAt j.A e.y k) (dawn j v)).age.on)
    (ties : Front.Ties (r.L:ℤ) (r.R:ℤ) (s:ℝ) (E:ℝ) e.WMem_w e.WTie_w) :
    ∃ Z : ℝ, ∀ {n t w}, e.CentreLost r v T g n t w → w+18000*j.s.high ≤ E →
      (∀ u, (s:ℝ) ≤ u → u < w → e.WMem_w n u) ∨
      (∃ m t' w', e.CentreLost r v T g m t' w' ∧ Front.Paid (s:ℝ) e.WMem_w e.Heft m w' ∧ w' ≤ w+11300*j.s.high ∧
        w ≤ w'+22900*j.s.high) ∨
      (w ≤ Z+29000*j.s.high ∧ Z ≤ w+22700*j.s.high) :=
  q.wall_right f init big clear (held_of_planted seen) Td clean
    (fun _ _ hw h => h.young q.core.size ((hw.trans Td).trans (stride (by norm_num) v)))
    gd old lends gs ET hR LR size roomL ties

/-- The charge for the losses of a band that reaches the left end of the row, in mirrored coordinates, from the
ages of its members at dawn. -/
theorem Urgent.wall_left' (hL : r.L = 0) (LR : r.L < r.R) (size : r.R ≤ r.L+42) (roomR : r.R+22 ≤ j.s.Q)
    (_ : n₀ ≤ 1000000000)
    (_ : ∀ k, r.L ≤ k → k < r.R → member j.A (Seventeen.baseAt j.A e.y k) (dawn j v) →
      Safe_w j.s n₀ (spot j (Seventeen.baseAt j.A e.y k) (dawn j v)).age.on)
    (ties : Front.Ties (r.L:ℤ) (r.R:ℤ) (s:ℝ) (E:ℝ) e.WMem_w e.WTie_w) :
    ∃ Z : ℝ, ∀ {n t w}, e.CentreLost r v T g (-n) t w → w+18000*j.s.high ≤ E →
      (∀ u, (s:ℝ) ≤ u → u < w → e.WMem_w (-n) u) ∨
      (∃ m t' w', e.CentreLost r v T g (-m) t' w' ∧ Front.Paid (s:ℝ) (fun m => e.WMem_w (-m)) (fun m => e.Heft (-m)) m w' ∧
        w' ≤ w+11300*j.s.high ∧ w ≤ w'+22900*j.s.high) ∨
      (w ≤ Z+29000*j.s.high ∧ Z ≤ w+22700*j.s.high) :=
  q.wall_left f init big clear (held_of_planted seen) Td clean
    (fun _ _ hw h => h.young q.core.size ((hw.trans Td).trans (stride (by norm_num) v)))
    gd old lends gs ET hL LR size roomR ties
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
