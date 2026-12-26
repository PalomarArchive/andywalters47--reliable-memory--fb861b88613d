module

public import Short22.AgeOwnB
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

/-! Ages of own members up to dusk. The induction of `Mine/AgeOwnB.lean` over the own members of pitches that are not
sore runs on past dawn unchanged. -/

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

section
variable (q : e.Urgent i v c b) (f : funded j.s) {lo hi : ℕ}
include q f

/-- `own_reach` at any date after v+140. The birth of an own member from a sore donor: the newborn is within 60 steps of a boundary age, or of the age,
less than 60 dwells before, of an own member of the first pitch behind the donor that is not sore or is a flank. -/
theorem Urgent.late_reach (hiQ : hi < j.s.Q) (endL : lo = 0 ∨ flank (j:=j) r lo)
    (endR : hi+1 = j.s.Q ∨ flank (j:=j) r hi)
    (close : ∀ {y z t u}, hitAt j.s j.L j.h e.y e.a false y t → hitAt j.s j.L j.h e.y e.a false z u →
      |y-z| < 11*(j.s.B:ℤ)+2*((j.s.B:ℤ)/10)-(j.s.B:ℤ)/2)
    (kl : lo ≤ k) (kh : k ≤ hi) (inside : if dir then k < hi else lo < k) (x0 : v+140*j.s.high ≤ x)
    (x6 : x ≤ v+60000000*j.s.high) (born : Restored j.A (Seventeen.baseAt j.A e.y k) dir u x s) (own : e.Own k x)
    (sd : e.sore (Support.walk dir k 1)) (nfl : ¬flank (j:=j) r (Support.walk dir k 1)) :
    Safe j.s 60 (spot j (Seventeen.baseAt j.A e.y k) x).age.on ∨
    ∃ m y, lo ≤ m ∧ m ≤ hi ∧ (if dir then k+2 ≤ m else m+2 ≤ k) ∧ (¬e.sore m ∨ flank (j:=j) r m) ∧
      (∀ l, (if dir then k < l ∧ l < m else m < l ∧ l < k) → e.sore l ∧ ¬flank (j:=j) r l) ∧
      y < x ∧ x ≤ y+60*j.s.high ∧ e.Own m y ∧
      round j.s.U 60 (spot j (Seventeen.baseAt j.A e.y m) y).age.on
        (spot j (Seventeen.baseAt j.A e.y k) x).age.on := by
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have on : k < j.s.Q := by omega
  obtain ⟨off,downer⟩ := q.own_donor f on ((stride (by norm_num) v).trans x0) x6 born own
  have on' := walk_on on off
  have ux := born.before
  have new : member j.A (Seventeen.baseAt j.A e.y k) x := born.held x ⟨le_rfl,born.ordered⟩
  have room : 4*j.s.Q < j.s.U := by
    have young := q.initial_age ⟨le_self_add.trans q.land.near.le,le_rfl⟩ on
    omega
  have x23 : v+23*j.s.high < x := lt_of_lt_of_le
    (add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num : (23:Time) < 140) pos) _) x0
  obtain ⟨prun,meet⟩ := born.parent j.ground (j.protocol f) (first_tests q.hit q.room on x6) x23 le_rfl
  obtain ⟨-,-,can,wish,-⟩ := born.born.issued new (j.protocol f).heal
  rw [beside_walk off] at prun meet can wish
  have u139 : v+139*j.s.high ≤ u := by
    refine le_of_add_le_add_right (a:=j.s.high) (le_trans (le_of_eq ?_) (x0.trans born.short.le))
    ring
  have there : member j.A (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) u := (own_iff.mp downer).1
  have act : (j.A.F (j.A.h (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) u)).kind.live := by
    rw [show (j.A.F (j.A.h (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) u)).kind = .member from there]; trivial
  have u6 := ux.le.trans x6
  obtain ⟨s',su,us,made⟩ := recent_input j.ground
    (Support.inspect (first_tests q.hit q.room on' u6) ((stride (by norm_num) v).trans u139) le_rfl) act (by
      refine le_trans ?_ (le_add_self.trans u139)
      exact le_mul_of_one_le_left zero_le (by norm_num))
  have rule : Control.Follows (j.readControl (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) s')
    (j.cell (j.A.h (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) u)).2 := j.physical (atTime j.A.h s') _ _ made
  have ann := wish_read rule (by
    intro no
    exact Kind.noConfusion ((show Kind.member = Kind.vac from there.symm.trans no))) wish
  have deep : 21 < depthAt j.A (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) s' dir := by
    have := ann.2.1
    rw [Bool.not_not] at this
    exact this
  have ms : member j.A (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) s' := ann.1.2.1
  have s137 : v+137*j.s.high ≤ s' := by
    refine le_of_add_le_add_right (a:=2*j.s.high) (le_trans (le_of_eq ?_) (u139.trans us.le))
    ring
  have s24 : v+24*j.s.high ≤ s' := (stride (by norm_num) v).trans s137
  have s70 : v+70*j.s.high ≤ s' := (stride (by norm_num) v).trans s137
  have xs3 : x < s'+3*j.s.high := by
    calc x < u+j.s.high := born.short
      _ ≤ s'+2*j.s.high+j.s.high := add_le_add_left us.le _
      _ = _ := by ring
  have dx : member j.A (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) x := prun.live x ⟨ux.le,le_rfl⟩
  have ixs : e.Idx (Support.walk dir k 1) s' :=
    (own_iff.mp ((q.own_move f on' s24 su.le
      (us.trans_le (stride (by norm_num) s')) u6 ms there).mpr downer)).2
  have r1 := q.early_steady on' s24 su.le us.le u6 ms there
  have r2 := q.early_steady on' (s24.trans su.le) ux.le
    (born.short.le.trans (add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num)) _)) x6 there dx
  have sibk : siblings (spot j (Seventeen.baseAt j.A e.y k) x)
    (spot j (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) x) dir := meet
  have h₀ := Stage.near_on (sibling_offset sibk)
  have ageK := (on_lt (spot j (Seventeen.baseAt j.A e.y k) x).age)
  have ageS := (on_lt (spot j (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) s').age)
  have r13 : round j.s.U 13 (spot j (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) s').age.on
      (spot j (Seventeen.baseAt j.A e.y k) x).age.on := by
    have r12 := r1.trans ageS (on_lt (spot j _ u).age) (on_lt (spot j _ x).age) r2
    refine r12.trans ageS (on_lt (spot j _ x).age) ageK (m:=1) ?_
    unfold round; omega
  have walk := q.reach_walk f (dir:=dir) on' s70 ((su.le.trans ux.le).trans x6) ms ixs deep
  have edge : ∀ i ≤ 21, (∃ A, A = Gacs.Paper.Frontier.Shift.back % j.s.U ∧
      round j.s.U (2*i) (spot j (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) s').age.on A) →
      Safe j.s 60 (spot j (Seventeen.baseAt j.A e.y k) x).age.on := by
    rintro i le ⟨A,hA,rA⟩
    have hA' : A < j.s.U := by rw [hA]; exact Nat.mod_lt _ (by have := Fifteen.long_age j.s; omega)
    exact (edge_safe q.window room hA ((rA.symm.trans hA' ageS ageK r13))).mono (by omega)
  let P : ℕ → Prop := fun i => i ≤ 20 ∧ (¬e.sore (Support.walk dir (Support.walk dir k 1) i) ∨
    flank (j:=j) r (Support.walk dir (Support.walk dir k 1) i))
  by_cases ex : ∃ i, P i
  swap
  · left
    rcases walk 20 (by norm_num) with ed|⟨rm,-⟩
    · exact edge 20 (by norm_num) ed
    exfalso
    have far : e.sore (Support.walk dir (Support.walk dir k 1) 20) := by
      by_contra no
      exact ex ⟨20,le_rfl,.inl no⟩
    cases dir
    · simp only [roomy,Support.walk,Bool.false_eq_true,ite_false] at rm far sd
      have := sore_span close far sd
      omega
    simp only [roomy,Support.walk,ite_true] at rm far sd
    have := sore_span close sd far
    omega
  have least := @Nat.find_min _ _ ex
  obtain ⟨i20,good⟩ := Nat.find_spec ex
  generalize Nat.find ex = i at least i20 good
  have i1 : 1 ≤ i := by
    by_contra no
    obtain rfl : i = 0 := by omega
    have w0 : Support.walk dir (Support.walk dir k 1) 0 = Support.walk dir k 1 := by
      cases dir <;> simp [Support.walk]
    rw [w0] at good
    rcases good with g|g
    · exact g sd
    exact nfl g
  rcases walk i (by omega) with ed|⟨rm,y,ys,sy,my,ry,ixy,-⟩
  · exact .inl (edge i (by omega) ed)
  right
  have bad : ∀ i', i' < i → e.sore (Support.walk dir (Support.walk dir k 1) i') ∧
      ¬flank (j:=j) r (Support.walk dir (Support.walk dir k 1) i') := by
    intro i' lt
    have := least lt
    simp only [P,not_and,not_or,not_not] at this
    exact this (by omega)
  have inrange : lo ≤ Support.walk dir (Support.walk dir k 1) i ∧ Support.walk dir (Support.walk dir k 1) i ≤ hi := by
    by_contra out
    cases dir
    · simp only [roomy,onward,Support.walk,Bool.false_eq_true,ite_false] at rm off out bad inside
      rcases endL with z|fl
      · omega
      have := (bad (k-1-lo) (by omega)).2
      rw [show k-1-(k-1-lo) = lo by omega] at this
      exact this fl
    simp only [roomy,onward,Support.walk,ite_true] at rm off out bad inside
    rcases endR with z|fl
    · omega
    have := (bad (hi-(k+1)) (by omega)).2
    rw [show k+1+(hi-(k+1)) = hi by omega] at this
    exact this fl
  have span : (i:Time)*(2*j.s.high) ≤ 40*j.s.high := by
    have : (i:Time) ≤ 20 := by exact_mod_cast i20
    calc (i:Time)*(2*j.s.high) ≤ 20*(2*j.s.high) := mul_le_mul_of_nonneg_right this zero_le
      _ = _ := by ring
  refine ⟨_,y,inrange.1,inrange.2,?_,good,?_,lt_of_le_of_lt ys (su.trans ux),?_,own_iff.mpr ⟨my,ixy⟩,?_⟩
  · cases dir <;> simp only [roomy,onward,Support.walk,Bool.false_eq_true,ite_false,ite_true] at rm off ⊢ <;> omega
  · intro l hl
    cases dir
    · simp only [roomy,onward,Support.walk,Bool.false_eq_true,ite_false] at rm off hl bad ⊢
      have := bad (k-1-l) (by omega)
      rwa [show k-1-(k-1-l) = l by omega] at this
    simp only [roomy,onward,Support.walk,ite_true] at rm off hl bad ⊢
    have := bad (l-(k+1)) (by omega)
    rwa [show k+1+(l-(k+1)) = l by omega] at this
  · calc x ≤ s'+3*j.s.high := xs3.le
      _ ≤ y+(i:Time)*(2*j.s.high)+3*j.s.high := add_le_add_left sy _
      _ ≤ y+40*j.s.high+3*j.s.high := add_le_add_left (add_le_add_right span _) _
      _ = y+43*j.s.high := by ring
      _ ≤ _ := stride (by norm_num) y
  exact ((ry.symm.trans (on_lt (spot j _ y).age) ageS ageK r13)).mono (by omega)
end

section
variable (q : e.Urgent i v c b) (clear : e.nearClear r) (seen : e.planted r c (dusk j v))
include q clear seen

/-- A flank pitch holds a member with a safe age at every date up to dusk. -/
theorem Urgent.flank_late (fl : flank (j:=j) r k) {y : Time} (by' : b ≤ y) (dd : y ≤ dusk j v) :
    member j.A (Seventeen.baseAt j.A e.y k) y ∧ Safe j.s 0 (spot j (Seventeen.baseAt j.A e.y k) y).age.on := by
  have cy : c ≤ y := (le_self_add.trans q.land.near.le).trans by'
  have six : y ≤ v+60000000*j.s.high := dd.trans (stride (by norm_num) v)
  have young := q.near_age clear fl ⟨cy,six.trans q.room.le⟩ six (fun n o w h => seen n o w ⟨h.1,h.2.trans dd⟩)
  change (spot j (Seventeen.baseAt j.A e.y k) y).age.on+4*j.s.Q < j.s.U at young
  exact ⟨(seen k fl y ⟨cy,dd⟩).1,_,young,.inl ⟨by omega,by omega⟩⟩
end

section
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (clear : e.nearClear r) (seen : e.planted r c (dusk j v)) {lo hi W D : ℕ} {Tc : Time}
include q f init big clear seen

/-- Within the dwell after Tc, between v+140 and dusk: an own member of a pitch that is not sore, which stood at Tc or was
born since from the side `dir`, is safe, with 66 more steps for each pitch up to the end of the range on that side. -/
theorem Urgent.late_lineage (hiQ : hi < j.s.Q) (endL : lo = 0 ∨ flank (j:=j) r lo)
    (endR : hi+1 = j.s.Q ∨ flank (j:=j) r hi) (close : ∀ {y z t u}, hitAt j.s j.L j.h e.y e.a false y t → hitAt j.s j.L j.h e.y e.a false z u →
      |y-z| < 11*(j.s.B:ℤ)+2*((j.s.B:ℤ)/10)-(j.s.B:ℤ)/2)
    (c0 : v+140*j.s.high ≤ Tc)
    (J : ∀ k y, lo ≤ k → k ≤ hi → ¬e.sore k → v+60*j.s.high ≤ y → y ≤ Tc →
      e.Own k y → Safe j.s D (spot j (Seventeen.baseAt j.A e.y k) y).age.on)
    (dir : Bool) :
    ∀ n k s, lo ≤ k → k ≤ hi → ¬e.sore k → (if dir then hi ≤ k+n else k ≤ lo+n) → Tc ≤ s → s ≤ Tc+j.s.high →
      s ≤ dusk j v → e.Own k s →
      (member j.A (Seventeen.baseAt j.A e.y k) Tc ∨
        ∃ u x, Tc < x ∧ Restored j.A (Seventeen.baseAt j.A e.y k) dir u x s) →
      Safe j.s (D+132+66*n) (spot j (Seventeen.baseAt j.A e.y k) s).age.on := by
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have wide (z : Time) : z+j.s.high ≤ z+2*j.s.high := by
    rw [two_mul,←add_assoc]; exact le_self_add
  have far88 (z : Time) : z+j.s.high < z+88*j.s.high :=
    add_lt_add_right (lt_mul_of_one_lt_left pos (by norm_num)) _
  have base23 : v+23*j.s.high ≤ Tc := (stride (by norm_num) v).trans c0
  have base24 : v+24*j.s.high ≤ Tc := (stride (by norm_num) v).trans c0
  have base60 : v+60*j.s.high ≤ Tc := (stride (by norm_num) v).trans c0
  have bv : b ≤ v := q.land.drySide.le
  have bTc : b ≤ Tc := bv.trans (le_self_add.trans c0)
  have six : dusk j v ≤ v+60000000*j.s.high := stride (by norm_num) v
  have yg : ∀ m, m < j.s.Q → ¬e.sore m → ∀ t, t ≤ v+60000000*j.s.high →
      Seventeen.young j.A (Seventeen.baseAt j.A e.y m) Tc t := by
    intro m on ns t t6 z z₀ z₁ no live
    exact (Nat.le_add_right _ _).trans_lt (q.mild_young f init big on ns (bTc.trans z₀) (z₁.trans t6) no live)
  have core : ∀ n, (∀ k s, lo ≤ k → k ≤ hi → ¬e.sore k → (if dir then hi+1 ≤ k+n else k+1 ≤ lo+n) → Tc ≤ s →
      s ≤ Tc+j.s.high → s ≤ dusk j v → e.Own k s →
      (member j.A (Seventeen.baseAt j.A e.y k) Tc ∨
        ∃ u x, Tc < x ∧ Restored j.A (Seventeen.baseAt j.A e.y k) dir u x s) →
      Safe j.s (D+132+66*(n-1)) (spot j (Seventeen.baseAt j.A e.y k) s).age.on) →
      ∀ k s, lo ≤ k → k ≤ hi → ¬e.sore k → (if dir then hi ≤ k+n else k ≤ lo+n) → Tc ≤ s →
      s ≤ Tc+j.s.high → s ≤ dusk j v → e.Own k s →
      (member j.A (Seventeen.baseAt j.A e.y k) Tc ∨
        ∃ u x, Tc < x ∧ Restored j.A (Seventeen.baseAt j.A e.y k) dir u x s) →
      Safe j.s (D+132+66*n) (spot j (Seventeen.baseAt j.A e.y k) s).age.on := by
    intro n IH k s kl kh ns meas Tcs sT1 sd own alt
    have mem := (own_iff.mp own).1
    have on : k < j.s.Q := by omega
    have s6 := sd.trans six
    by_cases m0 : member j.A (Seventeen.baseAt j.A e.y k) Tc
    · have r6 := q.early_steady on base24 Tcs (sT1.trans (wide Tc)) s6 m0 mem
      have own0 := (q.own_move f on base24 Tcs (sT1.trans_lt (far88 Tc)) s6 m0 mem).mpr own
      exact ((J k Tc kl kh ns base60 le_rfl own0).step (on_lt (spot j _ Tc).age) (on_lt (spot j _ s).age) r6).mono
        (by omega)
    obtain ⟨u,x,Tx,born⟩ := alt.resolve_left m0
    have xs := born.ordered
    have ux := born.before
    have xd := xs.trans sd
    have x6 := xd.trans six
    have new : member j.A (Seventeen.baseAt j.A e.y k) x := born.held x ⟨le_rfl,xs⟩
    have test := first_tests q.hit q.room on s6
    obtain ⟨prun,meet⟩ := born.parent j.ground (j.protocol f) test (base23.trans_lt Tx) xs
    have x24 : v+24*j.s.high ≤ x := base24.trans Tx.le
    have ownx := (q.own_move f on x24 xs ((sT1.trans (add_le_add_left Tx.le _)).trans_lt (far88 x)) s6 new
      mem).mpr own
    obtain ⟨off,downer⟩ := q.own_donor f on ((stride (by norm_num) v).trans (c0.trans Tx.le)) x6 born ownx
    have u24 : v+24*j.s.high ≤ u := by
      refine le_of_add_le_add_right (a:=j.s.high) (le_trans ?_ ((c0.trans Tx.le).trans born.short.le))
      rw [add_assoc,←add_one_mul]
      exact stride (by norm_num) v
    have on' := walk_on on off
    rw [beside_walk off] at prun meet
    have latent := (born.born.issued new (j.protocol f).heal).1
    have away : ∀ z ∈ Set.Ico u x, ¬member j.A (Seventeen.baseAt j.A e.y k) z := by
      intro z hz mz
      have same := born.born.2.2.2 z hz
      unfold member at mz
      rw [same,latent] at mz
      exact Kind.noConfusion mz
    have inside : if dir then k < hi else lo < k := by
      by_contra no
      cases dir
      · simp only [Bool.false_eq_true,ite_false,not_lt] at no
        obtain rfl : k = lo := by omega
        rcases endL with z|fl
        · simp only [onward,Bool.false_eq_true,ite_false] at off
          omega
        exact m0 (q.flank_late clear seen fl bTc ((Tcs.trans sd))).1
      simp only [ite_true,not_lt] at no
      obtain rfl : k = hi := by omega
      rcases endR with z|fl
      · simp only [onward,ite_true] at off
        omega
      exact m0 (q.flank_late clear seen fl bTc ((Tcs.trans sd))).1
    have dl : lo ≤ Support.walk dir k 1 ∧ Support.walk dir k 1 ≤ hi ∧
        (if dir then hi+1 ≤ Support.walk dir k 1+n else Support.walk dir k 1+1 ≤ lo+n) ∧ 1 ≤ n := by
      cases dir <;> simp only [Support.walk,Bool.false_eq_true,ite_false,ite_true] at inside meas ⊢ <;> omega
    have dx : member j.A (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) x := prun.live x ⟨ux.le,le_rfl⟩
    have sib : siblings (spot j (Seventeen.baseAt j.A e.y k) x)
      (spot j (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) x) dir := meet
    have r1 : round j.s.U 1 (spot j (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) x).age.on
        (spot j (Seventeen.baseAt j.A e.y k) x).age.on := by
      have near₀ := Stage.near_on (sibling_offset sib)
      unfold round; omega
    have xT1 : x ≤ Tc+j.s.high := xs.trans sT1
    have r6 := q.early_steady on (base24.trans Tx.le) xs
      (sT1.trans ((add_le_add_left Tx.le _).trans (wide x))) s6 new mem
    have kx : Safe j.s (D+126+66*n) (spot j (Seventeen.baseAt j.A e.y k) x).age.on := by
      by_cases fl : flank (j:=j) r (Support.walk dir k 1)
      · exact ((q.flank_late clear seen fl (bTc.trans Tx.le) xd).2.step (on_lt (spot j _ x).age)
          (on_lt (spot j _ x).age) r1).mono (by omega)
      by_cases sd' : e.sore (Support.walk dir k 1)
      · rcases q.late_reach f hiQ endL endR close kl kh inside (c0.trans Tx.le) x6 born ownx sd' fl with safe|
          ⟨m,y,ml,mh,far,good,between,yx,xy,owny,r50⟩
        · exact safe.mono (by omega)
        have my := (own_iff.mp owny).1
        have onm : m < j.s.Q := by omega
        have y90 : v+80*j.s.high ≤ y := by
          refine le_of_add_le_add_right (a:=60*j.s.high) (le_trans (le_of_eq ?_) ((c0.trans Tx.le).trans xy))
          ring
        have y24 : v+24*j.s.high ≤ y := (stride (by norm_num) v).trans y90
        have y60 : v+60*j.s.high ≤ y := (stride (by norm_num) v).trans y90
        have by' : b ≤ y := bv.trans (le_self_add.trans y90)
        have yd := yx.le.trans xd
        have y6 := yd.trans six
        have yT1 := yx.le.trans xT1
        have ym : Safe j.s (D+66+66*n) (spot j (Seventeen.baseAt j.A e.y m) y).age.on := by
          rcases good with nsm|flm
          swap
          · exact (q.flank_late clear seen flm by' yd).2.mono (by omega)
          by_cases yT : y ≤ Tc
          · exact (J m y ml mh nsm y60 yT owny).mono (by omega)
          have Ty := (lt_of_not_ge yT).le
          by_cases mm : member j.A (Seventeen.baseAt j.A e.y m) Tc
          · have r := q.early_steady onm base24 Ty (yT1.trans (wide Tc)) y6 mm my
            have ownm := (q.own_move f onm base24 Ty (yT1.trans_lt (far88 Tc)) y6 mm my).mpr owny
            exact ((J m Tc ml mh nsm base60 le_rfl ownm).step (on_lt (spot j _ Tc).age) (on_lt (spot j _ y).age) r).mono
              (by omega)
          obtain ⟨dm,um,xm,Txm,xmy,bornm,-,-,-⟩ := reborn f
            (tests_narrow (first_tests q.hit q.room onm y6) base23 le_rfl) (yg m onm nsm y y6) my le_rfl Ty mm
          have meas' : if dir then hi+1 ≤ m+n else m+1 ≤ lo+n := by
            cases dir <;> simp only [Bool.false_eq_true,ite_false,ite_true] at far meas ⊢ <;> omega
          by_cases same : dm = dir
          · subst same
            exact (IH m y ml mh nsm meas' Ty yT1 yd owny (.inr ⟨um,xm,Txm,bornm⟩)).mono (by omega)
          have flip : dm = !dir := by cases dir <;> cases dm <;> simp_all
          subst flip
          have xmd := xmy.trans yd
          have newm : member j.A (Seventeen.baseAt j.A e.y m) xm := bornm.held xm ⟨le_rfl,xmy⟩
          have ownxm := (q.own_move f onm (base24.trans Txm.le) xmy
            ((yT1.trans (add_le_add_left Txm.le _)).trans_lt (far88 xm)) y6 newm my).mpr owny
          have insm : if !dir then m < hi else lo < m := by
            cases dir <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true]
              at far ⊢ <;> omega
          have bad := between (Support.walk (!dir) m 1) (by
            cases dir <;> simp only [Support.walk,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,
              ite_true] at far ⊢ <;> omega)
          rcases q.late_reach f hiQ endL endR close ml mh insm (c0.trans Txm.le) (xmd.trans six) bornm ownxm bad.1 bad.2
            with safe|⟨m2,y2,m2l,m2h,far2,good2,between2,y2x,xy2,own2,-⟩
          · have r := q.early_steady onm (base24.trans Txm.le) xmy
              (yT1.trans ((add_le_add_left Txm.le _).trans (wide xm))) y6 newm my
            exact (safe.step (on_lt (spot j _ xm).age) (on_lt (spot j _ y).age) r).mono (by omega)
          exfalso
          have eq : m2 = k := by
            by_contra ne
            by_cases mid : if dir then k < m2 else m2 < k
            · have := between m2 (by
                cases dir <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true]
                  at far2 mid ⊢ <;> omega)
              rcases good2 with g|g
              · exact g this.1
              exact this.2 g
            exact ns (between2 k (by
              cases dir <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true]
                at far far2 mid ⊢ <;> omega)).1
          subst eq
          have my2 := (own_iff.mp own2).1
          have y2' : v+24*j.s.high ≤ y2 := by
            refine le_of_add_le_add_right (a:=60*j.s.high) (le_trans ?_ ((c0.trans Txm.le).trans xy2))
            rw [add_assoc,←add_mul]
            exact stride (by norm_num) v
          have lt : y2 < x := y2x.trans_le (xmy.trans yx.le)
          have short : x < y2+88*j.s.high := by
            calc x ≤ Tc+j.s.high := xT1
              _ < xm+j.s.high := add_lt_add_left Txm _
              _ ≤ y2+60*j.s.high+j.s.high := add_le_add_left xy2 _
              _ = y2+61*j.s.high := by ring
              _ ≤ _ := stride (by norm_num) y2
          have all := q.early_conv on y2' lt.le short x6 my2 new
          exact away (max y2 u) ⟨le_max_right _ _,max_lt lt ux⟩ (all _ ⟨le_max_left _ _,(max_lt lt ux).le⟩)
        exact (ym.step (on_lt (spot j _ y).age) (on_lt (spot j _ x).age) r50).mono (by omega)
      have dsafe : Safe j.s (D+132+66*(n-1))
          (spot j (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) x).age.on := by
        refine IH _ x dl.1 dl.2.1 sd' dl.2.2.1 Tx.le xT1 xd
          ((q.own_move f on' u24 ux.le (born.short.trans (far88 u)) x6 (own_iff.mp downer).1 dx).mp downer) ?_
        by_cases md : member j.A (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) Tc
        · exact .inl md
        right
        obtain ⟨dir',u',x',Tx',x'x,born',-,-,-⟩ := reborn f
          (tests_narrow (first_tests q.hit q.room on' x6) base23 le_rfl) (yg _ on' sd' x x6) dx le_rfl Tx.le md
        by_cases same : dir' = dir
        · subst same
          exact ⟨u',x',Tx',born'⟩
        exfalso
        have flip : dir' = !dir := by cases dir <;> cases dir' <;> simp_all
        subst flip
        obtain ⟨prun',-⟩ := born'.parent j.ground (j.protocol f) (first_tests q.hit q.room on' x6)
          (base23.trans_lt Tx') x'x
        have back : onward j.s (Support.walk dir k 1) (!dir) ∧ Support.walk (!dir) (Support.walk dir k 1) 1 = k := by
          cases dir <;> simp only [onward,Support.walk,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,
            ite_true] at off ⊢ <;> omega
        rw [beside_walk back.1,back.2] at prun'
        have kx' : member j.A (Seventeen.baseAt j.A e.y k) x' := prun'.live x' ⟨born'.before.le,le_rfl⟩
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
        have short : x < x'+88*j.s.high := by
          calc x ≤ Tc+j.s.high := xT1
            _ < x'+j.s.high := add_lt_add_left Tx' _
            _ ≤ _ := add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num)) _
        have all := q.early_conv on (base24.trans Tx'.le) lt.le short x6 kx' new
        exact away (max x' u) ⟨le_max_right _ _,max_lt lt ux⟩ (all _ ⟨le_max_left _ _,(max_lt lt ux).le⟩)
      exact (dsafe.step (on_lt (spot j _ x).age) (on_lt (spot j _ x).age) r1).mono (by omega)
    exact (kx.step (on_lt (spot j _ x).age) (on_lt (spot j _ s).age) r6).mono (by omega)
  intro n
  induction n with
  | zero =>
    refine core 0 ?_
    intro k s kl kh _ meas
    cases dir <;> simp only [Bool.false_eq_true,ite_false,ite_true] at meas <;> omega
  | succ n ih =>
    refine core (n+1) ?_
    intro k s kl kh ns meas
    refine ih k s kl kh ns ?_
    cases dir <;> simp only [Bool.false_eq_true,ite_false,ite_true] at meas ⊢ <;> omega

/-- One dwell before dusk. -/
theorem Urgent.late_slab (hiQ : hi < j.s.Q) (endL : lo = 0 ∨ flank (j:=j) r lo)
    (endR : hi+1 = j.s.Q ∨ flank (j:=j) r hi) (close : ∀ {y z t u}, hitAt j.s j.L j.h e.y e.a false y t → hitAt j.s j.L j.h e.y e.a false z u →
      |y-z| < 11*(j.s.B:ℤ)+2*((j.s.B:ℤ)/10)-(j.s.B:ℤ)/2) (span : hi ≤ lo+W)
    (c0 : v+140*j.s.high ≤ Tc)
    (J : ∀ k y, lo ≤ k → k ≤ hi → ¬e.sore k → v+60*j.s.high ≤ y → y ≤ Tc →
      e.Own k y → Safe j.s D (spot j (Seventeen.baseAt j.A e.y k) y).age.on)
    (kl : lo ≤ k) (kh : k ≤ hi) (ns : ¬e.sore k) (Tcs : Tc ≤ s) (sT1 : s ≤ Tc+j.s.high) (sd : s ≤ dusk j v)
    (own : e.Own k s) :
    Safe j.s (D+132+66*W) (spot j (Seventeen.baseAt j.A e.y k) s).age.on := by
  have mem := (own_iff.mp own).1
  have on : k < j.s.Q := by omega
  have base23 : v+23*j.s.high ≤ Tc := (stride (by norm_num) v).trans c0
  have bTc : b ≤ Tc := q.land.drySide.le.trans (le_self_add.trans c0)
  have s6 : s ≤ v+60000000*j.s.high := sd.trans (stride (by norm_num) v)
  by_cases m0 : member j.A (Seventeen.baseAt j.A e.y k) Tc
  · exact q.late_lineage f init big clear seen hiQ endL endR close c0 J false W k s kl kh ns
      (by simp only [Bool.false_eq_true,ite_false]; omega) Tcs sT1 sd own (.inl m0)
  have yg : Seventeen.young j.A (Seventeen.baseAt j.A e.y k) Tc s := by
    intro z z₀ z₁ no live
    exact (Nat.le_add_right _ _).trans_lt (q.mild_young f init big on ns (bTc.trans z₀) (z₁.trans s6) no live)
  obtain ⟨dir,u,x,Tx,-,born,-,-,-⟩ := reborn f (tests_narrow (first_tests q.hit q.room on s6) base23 le_rfl) yg
    mem le_rfl Tcs m0
  exact q.late_lineage f init big clear seen hiQ endL endR close c0 J dir W k s kl kh ns
    (by cases dir <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega) Tcs sT1 sd own
    (.inr ⟨u,x,Tx,born⟩)

/-- From v+140 on, dwell by dwell. -/
theorem Urgent.late_run (hiQ : hi < j.s.Q) (endL : lo = 0 ∨ flank (j:=j) r lo)
    (endR : hi+1 = j.s.Q ∨ flank (j:=j) r hi) (close : ∀ {y z t u}, hitAt j.s j.L j.h e.y e.a false y t → hitAt j.s j.L j.h e.y e.a false z u →
      |y-z| < 11*(j.s.B:ℤ)+2*((j.s.B:ℤ)/10)-(j.s.B:ℤ)/2) (span : hi ≤ lo+W) :
    ∀ N : ℕ, ∀ k y, lo ≤ k → k ≤ hi → ¬e.sore k → v+60*j.s.high ≤ y → y ≤ v+140*j.s.high+(N:Time)*j.s.high →
      y ≤ dusk j v → e.Own k y →
      Safe j.s (322+(132+66*W)*N) (spot j (Seventeen.baseAt j.A e.y k) y).age.on := by
  have bv : b ≤ v := q.land.drySide.le
  intro N
  induction N with
  | zero =>
    intro k y kl kh ns y₀ y₁ _ _
    rw [Nat.cast_zero,zero_mul,add_zero] at y₁
    exact (q.origin_safe (by omega) ns (bv.trans (le_self_add.trans y₀)) y₁).2.mono (by omega)
  | succ N ih =>
    intro k y kl kh ns y₀ y₁ yd mem
    by_cases early : y ≤ v+140*j.s.high+(N:Time)*j.s.high
    · exact (ih k y kl kh ns y₀ early yd mem).mono (by
        rw [Nat.mul_succ]; omega)
    have late := (lt_of_not_ge early).le
    have := q.late_slab f init big clear seen hiQ endL endR close span
      (Tc:=v+140*j.s.high+(N:Time)*j.s.high) le_self_add
      (fun k y kl kh ns y₀ y₁ m => ih k y kl kh ns y₀ y₁ (y₁.trans (late.trans yd)) m) kl kh ns late
      (by rw [Nat.cast_succ,add_one_mul,←add_assoc] at y₁; exact y₁) yd mem
    exact this.mono (by rw [Nat.mul_succ]; omega)

/-- Between v+140 and dusk every own member of a pitch of the range that is not sore is within 9100000000 steps
of a safe age. -/
theorem Urgent.late_safe (hiQ : hi < j.s.Q) (endL : lo = 0 ∨ flank (j:=j) r lo)
    (endR : hi+1 = j.s.Q ∨ flank (j:=j) r hi) (close : ∀ {y z t u}, hitAt j.s j.L j.h e.y e.a false y t → hitAt j.s j.L j.h e.y e.a false z u →
      |y-z| < 11*(j.s.B:ℤ)+2*((j.s.B:ℤ)/10)-(j.s.B:ℤ)/2) (span : hi ≤ lo+43)
    (kl : lo ≤ k) (kh : k ≤ hi) (ns : ¬e.sore k) {y : Time} (y₀ : v+140*j.s.high ≤ y) (yd : y ≤ dusk j v)
    (mem : e.Own k y) :
    Safe j.s 9100000000 (spot j (Seventeen.baseAt j.A e.y k) y).age.on := by
  have len : y ≤ v+140*j.s.high+((1513375:ℕ):Time)*j.s.high := by
    refine yd.trans (le_of_eq ?_)
    unfold dusk
    push_cast
    ring
  exact (q.late_run f init big clear seen hiQ endL endR close span 1513375 k y kl kh ns
    ((stride (by norm_num) v).trans y₀) len yd mem).mono (by omega)
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
