module

public import Mine.ShoreDoom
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

/-! UNCOMPILED (written 22 Dec 2026 without a build machine; nothing here has been checked by Lean).

The frame of an opening, the rim bound across it and the wrap case of its lone seam, for an opening that is
only known to have no struck pitch outside (`nearClear`) and keeps three pitches clear of each end. These are
`Urgent.kept`, `Urgent.kept_joint` (`Mine/FrameFlank`), `Urgent.shore_frame` (`Mine/ShoreFace`),
`Urgent.shore_gap` and `Urgent.bay_no_young_lip` (`Mine/ShoreDoom`) with `contained` replaced by `nearClear`:
the three facts about outside pitches that those proofs take from `contained` (`standing`, `long_young`,
`ridge_joint`) have the `nearClear` forms `near_standing`, `near_age`, `near_joint` in `Mine/NearFull`. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Chain Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {i k : ℕ}
  {v a b t X T : Time} {r : Rims j.s}

/-- `Urgent.kept` for an opening with no struck pitch outside. -/
theorem Urgent.near_kept (q : e.Urgent i v a b) (f : funded j.s) (cover : e.nearClear r)
    (c : Calendar e v b X) (last : T ≤ v+60000000*j.s.high) (seen : e.planted r a T)
    (fl : flank (j:=j) r k) (from₀ : X ≤ t+2*j.s.high) (stop : t ≤ T) : Kept e k t := by
  have ev : t ≤ e.v := stop.trans (last.trans q.room.le)
  rcases le_or_gt a t with now|early
  · have run := q.near_standing cover fl ⟨now,ev⟩ (fun n g w h => seen n g w ⟨h.1,h.2.trans stop⟩)
    exact ⟨run.live t ⟨now,le_rfl⟩,run.tests t ⟨now,le_rfl⟩,q.still_at f fl.1 run,
      q.near_age cover fl ⟨now,ev⟩ (stop.trans last) (fun n g w h => seen n g w ⟨h.1,h.2.trans stop⟩),
      q.quiet k fl.1 (cover k fl.1 fl.2) t ⟨now,ev⟩ run⟩
  obtain ⟨old,back⟩ := q.early_date c from₀ early
  obtain ⟨row,low⟩ := q.settled_back (back.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num [calendarWait]) zero_le) _)) old
  refine ⟨(row.2.2 k fl.1).2,?_,placed_of_members row fl.1,low k fl.1,(row.2.2 k fl.1).1.2⟩
  refine early_test f q.core.size q.first q.hit fl.1 (back.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)) ev fun y u hit side _ _ _ => ?_
  exact cover k fl.1 fl.2 ⟨y,u,hit,side⟩

/-- `Urgent.kept_joint` for an opening with no struck pitch outside. -/
theorem Urgent.near_kept_joint (q : e.Urgent i v a b) (f : funded j.s) (cover : e.nearClear r)
    (c : Calendar e v b X) (last : T ≤ v+60000000*j.s.high) (seen : e.planted r a T)
    (on : k+1 < j.s.Q) (out : k+1 < r.L ∨ r.R ≤ k) (from₀ : X ≤ t+2*j.s.high) (stop : t ≤ T) :
    joint j.A e.y t k := by
  rcases le_or_gt a t with now|early
  · exact q.near_joint f cover on out ⟨now,stop.trans (last.trans q.room.le)⟩
      (fun n g w h => seen n g w ⟨h.1,h.2.trans stop⟩)
  obtain ⟨old,back⟩ := q.early_date c from₀ early
  exact (q.settled_back (back.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num [calendarWait]) zero_le) _)) old).1.1.1.2 k on
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Chain Gap15 LipCount
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {i k : ℕ}
  {v a b t u w X T : Time} {r : Rims j.s}

/-- `Urgent.shore_frame` for an opening with no struck pitch outside. -/
theorem Urgent.near_frame (q : e.Urgent i v a b) (f : funded j.s) (cover : e.nearClear r)
    (wide : r.L+1 ≤ r.R) (l : 2 ≤ r.L) (h : r.R+2 ≤ j.s.Q) (size : 900000000000 ≤ j.s.Q)
    (c : Calendar e v b X) (last : T ≤ v+60000000*j.s.high) (seen : e.planted r a T)
    (long : X+23*j.s.high ≤ T) :
    Frame j e.y (r.L-2) (r.R+1) (X-2*j.s.high) X (X+23*j.s.high) T := by
  have H := high_pos j
  have width := r.middle (by omega) (by omega)
  unfold delta at width
  have old := c.old
  have two : 2*j.s.high ≤ X :=
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans old
  have eq : X-2*j.s.high+2*j.s.high = X := tsub_add_cancel_of_le two
  have back {t : Time} (ht : X-2*j.s.high ≤ t) : X ≤ t+2*j.s.high := eq.ge.trans (add_le_add_left ht _)
  have xT : X ≤ T := le_self_add.trans long
  have order : X-2*j.s.high ≤ T := tsub_le_self.trans xT
  have ev : T ≤ e.v := last.trans q.room.le
  have rows (t) (ht : t ∈ Set.Icc (X-2*j.s.high) X) := q.old_row f c (back ht.1) ht.2
  have kept (n) (on : n < j.s.Q) (out : n < r.L ∨ r.R ≤ n) (t) (ht : t ∈ Set.Icc (X-2*j.s.high) T) :
      Kept e n t := q.near_kept f cover c last seen ⟨on,out⟩ (back ht.1) ht.2
  have tied (n) (on : n+1 < j.s.Q) (out : n+1 < r.L ∨ r.R ≤ n) (t)
      (ht : t ∈ Set.Icc (X-2*j.s.high) T) : joint j.A e.y t n :=
    q.near_kept_joint f cover c last seen on out (back ht.1) ht.2
  have run (n) (on : n < j.s.Q) (out : n < r.L ∨ r.R ≤ n) :
      MemberRun j.A (baseAt j.A e.y n) (X-2*j.s.high) T :=
    ⟨j.ground,order,fun t ht => (kept n on out t ht).live,fun t ht => (kept n on out t ht).test⟩
  have rim (m) (hm : onRim (r.L-2) (r.R+1) m) : m < j.s.Q ∧ (m < r.L ∨ r.R ≤ m) := by
    unfold onRim at hm
    omega
  have date {t : Time} (ht : X-2*j.s.high ≤ t) : e.u ≤ t+6*j.s.high := by
    refine c.seen.trans ((add_le_add_left (back ht) _).trans ?_)
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (by rw [←NNReal.coe_le_coe]; norm_num) zero_le) _
  have cold (n) (on : n < j.s.Q) (t) (ht : t ∈ Set.Icc (X-2*j.s.high) X) :
      (plate j e.y t n).frozen.val = 0 := q.row_cold f c size on (date ht.1) ht.2
  refine ⟨by omega,by omega,by omega,by omega,eq.le,le_self_add,le_rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht m lo hi
    have on : m < j.s.Q := by omega
    exact ⟨((rows t ht).1.2.2 m on).2,placed_of_members (rows t ht).1 on,
      cold m (by omega) t ht⟩
  · intro t ht m lo hi
    have on : m+1 < j.s.Q := by omega
    exact (rows t ht).1.1.1.2 m on
  · intro m lo hi t ht
    exact q.late_test f c (by omega) ht.1 (ht.2.trans ev)
  · exact fun m hm => run m (rim m hm).1 (rim m hm).2
  · exact fun m hm t ht => (kept m (rim m hm).1 (rim m hm).2 t ht).seat
  · exact fun t ht => tied _ (by omega) (by omega) t ht
  · exact fun t ht => tied _ (by omega) (by omega) t ht
  · exact fun m hm t ht => (kept m (rim m hm).1 (rim m hm).2 t ht).top
  · intro t ht pay pt
    refine paid_shore (j:=j) (c:=fun n => baseAt j.A e.y (r.L-2-n)) (N:=r.L-2) (dir:=false)
      ?_ eq.le ?_ ?_ ?_ ?_ (r.L-2) 0 (by omega) t ht pay pt
    · intro n hn
      have := (j.pitch_next e.y (r.L-2-(n+1))).2
      rw [show r.L-2-(n+1)+1 = r.L-2-n by omega] at this
      exact this
    · exact fun n hn => run _ (by omega) (by omega)
    · intro n hn t ht
      have := tied (r.L-2-(n+1)) (by omega) (by omega) t ht
      unfold joint at this
      rw [show r.L-2-(n+1)+1 = r.L-2-n by omega] at this
      exact Thirteen.swap _ _ _ this
    · intro t ht
      exact end_seat false (by omega) (kept _ (by omega) (by omega) t ht).seat (by simp)
    · exact fun n hn t ht _ => cold _ (by omega) t ht
  · intro t ht pay pt
    refine paid_shore (j:=j) (c:=fun n => baseAt j.A e.y (r.R+1+n)) (N:=j.s.Q-2-r.R) (dir:=true)
      ?_ eq.le ?_ ?_ ?_ ?_ (j.s.Q-2-r.R) 0 (by omega) t ht pay pt
    · exact fun n hn => (j.pitch_next e.y (r.R+1+n)).1
    · exact fun n hn => run _ (by omega) (by omega)
    · exact fun n hn t ht => tied (r.R+1+n) (by omega) (by omega) t ht
    · intro t ht
      exact end_seat true (by omega) (kept _ (by omega) (by omega) t ht).seat (by simp; omega)
    · exact fun n hn t ht _ => cold _ (by omega) t ht
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15 Chain
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n : ℕ} {a b c s t u v w z X : Time}
  {e : j.RecoveryWindow} {r : Rims j.s}

/-- `Urgent.shore_gap` for an opening with no struck pitch outside: the clocks of any two pitches on either
side of the opening, at every date after the damage. -/
theorem Urgent.near_gap (q : e.Urgent i v a b) (f : funded j.s) (cover : e.nearClear r)
    (wide : r.L+1 ≤ r.R) (l : 2 ≤ r.L) (h : r.R+2 ≤ j.s.Q) (size : 900000000000 ≤ j.s.Q)
    (late : 300000000002*j.s.high < b)
    (last : t ≤ v+60000000*j.s.high) (seen : e.planted r a t) (from₀ : v+23*j.s.high ≤ t)
    (lo : m+2 ≤ r.L) (hi : r.R+1 ≤ n) (on : n < j.s.Q) :
    |axis (plate j e.y t m)-axis (plate j e.y t n)| ≤ (n:ℤ)-m := by
  obtain ⟨X,c⟩ := q.calendar late
  have xt : X+23*j.s.high ≤ t := (add_le_add_left c.before.le _).trans from₀
  have across := rim_bound f (q.near_frame f cover wide l h size c last seen xt) t
    ⟨le_self_add.trans xt,le_rfl⟩
  have kept (n) (on : n < j.s.Q) (out : n < r.L ∨ r.R ≤ n) : Kept e n t :=
    q.near_kept f cover c last seen ⟨on,out⟩ ((le_self_add.trans xt).trans le_self_add) le_rfl
  have tied (n) (on : n+1 < j.s.Q) (out : n+1 < r.L ∨ r.R ≤ n) : joint j.A e.y t n :=
    q.near_kept_joint f cover c last seen on out ((le_self_add.trans xt).trans le_self_add) le_rfl
  have left := axis_span (j:=j) (x:=e.y) (t:=t) (show m ≤ r.L-2 by omega)
    (fun n _ _ => (kept n (by omega) (by omega)).seat)
    (fun n _ _ => by have := (kept n (by omega) (by omega)).top; omega)
    (fun n _ _ => tied n (by omega) (by omega))
  have right := axis_span (j:=j) (x:=e.y) (t:=t) hi
    (fun n _ _ => (kept n (by omega) (by omega)).seat)
    (fun n _ _ => by have := (kept n (by omega) (by omega)).top; omega)
    (fun n _ _ => tied n (by omega) (by omega))
  rw [abs_le] at *
  omega

/-- `Urgent.bay_no_young_lip` for an opening with no struck pitch outside and two pitches clear of each end:
a lone seam with a lip at age 28 or less cannot keep the rim bound at its first date and 3076 dwells later.
The wrap of the clocks is handled by `EndDuel`, which is NOT proved. -/
theorem Urgent.near_no_young_lip (duel : EndDuel) (q : e.Urgent i v a b) (f : funded j.s)
    (cover : e.nearClear r) (l : 2 ≤ r.L) (h : r.R+2 ≤ j.s.Q) (kl : r.L ≤ k+1) (kr : k < r.R)
    (g : Alone j e.y k s (s+3590*j.s.high)) (as : a ≤ s) (start₀ : v+22*j.s.high ≤ s)
    (last : s+3590*j.s.high ≤ v+60000000*j.s.high) (seen : e.planted r a (s+3590*j.s.high))
    (lip : (plate j e.y s (r.L-1)).age.on ≤ 28 ∨ (plate j e.y s r.R).age.on ≤ 28)
    (gap₀ : |axis (plate j e.y s (k-armLen j k true))-axis (plate j e.y s (k+1+armLen j k false))| ≤
      ((armLen j k true+armLen j k false+1:ℕ):ℤ))
    (gap₁ : |axis (plate j e.y (s+3076*j.s.high) (k-armLen j k true))-
      axis (plate j e.y (s+3076*j.s.high) (k+1+armLen j k false))| ≤
        ((armLen j k true+armLen j k false+1:ℕ):ℤ)) : False := by
  have gL := g.L
  have gR := g.R
  have reachL : armLen j k true = min 62 k := rfl
  have reachR : armLen j k false = min 62 (j.s.Q-2-k) := rfl
  have width := r.middle (by omega) (by omega)
  unfold delta at width
  have big := q.core.size
  have size : 2000000 < j.s.U := by
    have := q.initial_age (t:=b) ⟨le_self_add.trans q.land.near.le,le_rfl⟩ (k:=0) (by omega)
    omega
  have flanks (w) (hw : w ∈ Set.Icc s (s+3590*j.s.high)) (n) (on : n < j.s.Q)
      (out : n < r.L ∨ r.R ≤ n) : (plate j e.y w n).age.on+4*j.s.Q < j.s.U :=
    q.near_age cover ⟨on,out⟩ ⟨as.trans hw.1,hw.2.trans (last.trans q.room.le)⟩ (hw.2.trans last)
      (fun n o z y => seen n o z ⟨y.1,y.2.trans hw.2⟩)
  have first : s ∈ Set.Icc s (s+3590*j.s.high) := ⟨le_rfl,le_self_add⟩
  have mid₁ : s+3076*j.s.high ∈ Set.Icc s (s+3590*j.s.high) :=
    ⟨le_self_add,add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _⟩
  -- at s both lips and both far pitches are young on the ordinary clock
  have left := row_span (j:=j) (f:=plate j e.y s) (show k-armLen j k true ≤ r.L-1 by omega)
    (fun n _ hn => by have := flanks _ first n (by omega) (.inl (by omega)); omega)
    (fun n _ hn => g.paired _ first n (by omega) (by omega))
  have right := row_span (j:=j) (f:=plate j e.y s) (show r.R ≤ k+1+armLen j k false by omega)
    (fun n _ hn => by have := flanks _ first n (by omega) (.inr (by omega)); omega)
    (fun n _ hn => g.paired _ first n (by omega) (by omega))
  have far := gap_ages_near (j:=j) (f:=plate j e.y s) (l:=k-armLen j k true) (h:=k+1+armLen j k false)
    (w:=armLen j k true+armLen j k false+1) (by omega)
    (g.pos _ first _ (by omega)) (g.pos _ first _ (by omega)) gap₀
  have ll : (plate j e.y s (r.L-1)).age.on ≤ 500 := by omega
  have rr : (plate j e.y s r.R).age.on ≤ 500 := by omega
  have ml := mid_young size (ll.trans (by decide))
  have mr := mid_young size (rr.trans (by decide))
  have start (n) (on : n < j.s.Q) (lo : k ≤ n+129) (hi : n ≤ k+130) : |mid (plate j e.y s n)| ≤ 1000 := by
    have link (m) (hm : m+1 < j.s.Q) (ne : m ≠ k) := g.paired _ first m hm ne
    rcases le_or_gt n k with c|c
    · rcases le_total n (r.L-1) with o|o
      · have := (mid_row (f:=plate j e.y s) size o (by omega)
          (fun m _ _ => link m (by omega) (by omega))).2 (by rw [ml,abs_le]; omega)
        rw [ml,abs_le] at this
        rw [abs_le]
        omega
      have := (mid_row (f:=plate j e.y s) size o (by omega)
        (fun m _ _ => link m (by omega) (by omega))).1 (by rw [ml,abs_le]; omega)
      rw [ml,abs_le] at this
      rw [abs_le]
      omega
    rcases le_total n r.R with o|o
    · have := (mid_row (f:=plate j e.y s) size o (by omega)
        (fun m _ _ => link m (by omega) (by omega))).2 (by rw [mr,abs_le]; omega)
      rw [mr,abs_le] at this
      rw [abs_le]
      omega
    have := (mid_row (f:=plate j e.y s) size o (by omega)
      (fun m _ _ => link m (by omega) (by omega))).1 (by rw [mr,abs_le]; omega)
    rw [mr,abs_le] at this
    rw [abs_le]
    omega
  have small (w) (hw : w ∈ Set.Icc s (s+3590*j.s.high)) (n) (on : n < j.s.Q) (lo : k ≤ n+129) (hi : n ≤ k+130) :
      |mid (plate j e.y w n)| ≤ 300000 := by
    have s₀ := start n on lo hi
    have move : |mid (plate j e.y w n)-mid (plate j e.y s n)| ≤ 2*(3590:ℕ)+2 :=
      mid_drift (N:=3590) ((g.life n on).until hw.1 hw.2) size
        (le_trans s₀ (by norm_num)) (by norm_num) (hw.2.trans (by norm_num))
    push_cast at move
    rw [abs_le] at *
    omega
  have loop : NearLoop j e.y k s (s+3590*j.s.high) := by
    refine ⟨gL,gR,le_rfl,size,g.life,g.pos,small,g.paired,fun w hw => ?_,g.apart,
      fun w hw c _ => ?_⟩
    swap
    · have on : (if c then 0 else j.s.Q-1) < j.s.Q := by split <;> omega
      exact q.quiet_end f c ⟨start₀.trans hw.1,hw.2.trans last⟩ ((g.life _ on).live w hw) (g.pos w hw _ on)
    have lk : k < j.s.Q := by omega
    have rk : k+1 < j.s.Q := by omega
    refine ⟨j.registered ((g.life _ lk).live _ hw),j.registered ((g.life _ rk).live _ hw),?_,g.hue w hw⟩
    have h₀ := g.pos w hw k lk
    have h₁ := g.pos w hw (k+1) rk
    change (Seventeen.row j.A e.y w (k+1)).addr.val = (Seventeen.row j.A e.y w k).addr.val+sign true
    rw [h₀,h₁]
    simp [sign]
  -- the two far pitches are still young at the reading, so both heights agree there
  have same (n) (on : n < j.s.Q) (out : n < r.L ∨ r.R ≤ n) (young : (plate j e.y s n).age.on ≤ 1000) :
      axisM (plate j e.y (s+3076*j.s.high) n) = axis (plate j e.y (s+3076*j.s.high) n) := by
    have move : (plate j e.y (s+3076*j.s.high) n).age.on ≤ (plate j e.y s n).age.on+(2*3076+2) :=
      (drift_short (N:=3076) ((g.life n on).until mid₁.1 mid₁.2)
        (fun w hw => by
          have : (plate j e.y w n).age.on+4*j.s.Q < j.s.U :=
            flanks w ⟨hw.1,hw.2.trans mid₁.2⟩ n on out
          change (plate j e.y w n).age.on < _
          omega) (by norm_num)).2
    unfold axisM axis
    rw [mid_young size (by omega)]
  have wide := duel loop
  dsimp only at wide
  rw [same (k-armLen j k true) (by omega) (.inl (by omega)) (by omega),
    same (k+1+armLen j k false) (by omega) (.inr (by omega)) (by omega)] at wide
  exact wide.not_ge gap₁
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.near_frame
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.near_gap
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.near_no_young_lip
