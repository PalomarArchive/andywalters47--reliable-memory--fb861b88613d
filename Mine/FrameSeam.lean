module

public import Mine.FrameLoop
public import Mine.FrameClocks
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

/-! The wrap case of the seam. A lip at age 28 or less puts every centred age near the seam within a few
hundred of 0, whatever pitches sit on the final tick, and 3590 dwells move it by at most 7182. So the wide
duel runs on centred ages and contradicts the rim bound. The seam clocks then follow from `RimBound` alone. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15 Chain
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {i k m n N : ℕ}
  {v a b s t u w z : Time} {r r₀ : Rims j.s} {x y : ℤ}

/-- One link or one call moves a small centred age by at most one. -/
theorem mid_step {s : Level} {y z : Cell s} (big : 2000000 < s.U) (h : |offset y.age z.age| ≤ 1)
    (small : |mid y| ≤ 300000) : |mid z-mid y| ≤ 1 := by
  have e : mid z = mid y+offset y.age z.age := by
    refine mid_eq big (offset_lift (represents_mid y)) ?_
    rw [abs_le] at *
    omega
  rwa [e,add_sub_cancel_left]

theorem mid_young {s : Level} {z : Cell s} (big : 2000000 < s.U) (h : z.age.on ≤ 300000) :
    mid z = z.age.on :=
  mid_eq big (lift_self z) (by rw [abs_le]; omega)

/-- Centred ages along a joined stretch of the row, read in either direction. -/
theorem mid_row {f : ℕ → Cell j.s} (big : 2000000 < j.s.U) (mn : m ≤ n) (short : n ≤ m+300)
    (links : ∀ l, m ≤ l → l < n → siblings (f l) (f (l+1)) true) :
    (|mid (f m)| ≤ 200000 → |mid (f n)-mid (f m)| ≤ (n:ℤ)-m) ∧
    (|mid (f n)| ≤ 200000 → |mid (f n)-mid (f m)| ≤ (n:ℤ)-m) := by
  constructor
  · intro small
    induction n, mn using Nat.le_induction with
    | base => simp
    | succ n h ih =>
      have prev := ih (by omega) (fun l a b => links l a (by omega))
      have step := mid_step big (sibling_offset (links n h (by omega)))
        (by rw [abs_le] at *; omega)
      push_cast
      rw [abs_le] at *
      omega
  intro small
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le mn
  clear mn
  induction c generalizing m with
  | zero => simp
  | succ c ih =>
    have eq : m+(c+1) = m+1+c := by omega
    have prev := ih (m:=m+1) (by omega) (fun l a b => links l (by omega) (by omega)) (by rwa [←eq])
    rw [←eq] at prev
    have step := mid_step big (sibling_offset (Thirteen.swap _ _ _ (links m le_rfl (by omega))))
      (by push_cast at prev; rw [abs_le] at *; omega)
    push_cast at prev ⊢
    rw [abs_le] at *
    omega

/-- A member's centred age moves by at most one a call, through the final tick as well. -/
theorem mid_drift (run : MemberRun j.A y a b) (big : 2000000 < j.s.U)
    (small : |mid (j.A.F (j.h y a)).toCell| ≤ 100000) (few : N ≤ 50000)
    (short : b ≤ a+(N:Time)*j.s.high) :
    |mid (j.A.F (j.h y b)).toCell-mid (j.A.F (j.h y a)).toCell| ≤ 2*N+2 := by
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite y y run.first
  have ticks : g.n ≤ 2*N+2 := j.grid_span run g short
  let c (n : ℕ) := (j.A.F (j.h y (g.date n))).toCell
  have diff n (h : n ≤ g.n) : |mid (c n)-mid (c 0)| ≤ n := by
    have zero : |mid (c 0)| ≤ 100000 := by simpa only [c,g.first] using small
    induction n with
    | zero => simp
    | succ n ih =>
      have prev := ih (Nat.le_of_succ_le h)
      have step := mid_step (y:=c n) (z:=c (n+1)) big (j.pin_step run g h)
        (by rw [abs_le] at *; omega)
      push_cast
      rw [abs_le] at *
      omega
  have all := diff g.n le_rfl
  simp only [c,g.first,g.last] at all
  exact all.trans (by exact_mod_cast ticks)

/-- A lone seam with a young lip cannot keep the rim bound at its first date and 3076 dwells later. -/
theorem Urgent.no_young_lip (q : e.Urgent i v a b) (cover : e.contained r)
    (l : 130 ≤ r.L) (h : r.R+130 ≤ j.s.Q) (kl : r.L ≤ k+1) (kr : k < r.R)
    (g : Lone j e.y k s (s+3590*j.s.high)) (as : a ≤ s)
    (last : s+3590*j.s.high ≤ v+60000000*j.s.high) (seen : e.planted r a (s+3590*j.s.high))
    (lip : (plate j e.y s (r.L-1)).age.on ≤ 28 ∨ (plate j e.y s r.R).age.on ≤ 28)
    (gap₀ : |axis (plate j e.y s (k-62))-axis (plate j e.y s (k+63))| ≤ 125)
    (gap₁ : |axis (plate j e.y (s+3076*j.s.high) (k-62))-
      axis (plate j e.y (s+3076*j.s.high) (k+63))| ≤ 125) : False := by
  have width := r.middle (by omega) (by omega)
  unfold delta at width
  have big := q.core.size
  have size : 2000000 < j.s.U := by
    have := q.initial_age (t:=b) ⟨le_self_add.trans q.land.near.le,le_rfl⟩ (k:=0) (by omega)
    omega
  have flanks (w) (hw : w ∈ Set.Icc s (s+3590*j.s.high)) (n) (on : n < j.s.Q)
      (out : n < r.L ∨ r.R ≤ n) : (plate j e.y w n).age.on+4*j.s.Q < j.s.U :=
    q.long_young cover ⟨on,out⟩ ⟨as.trans hw.1,hw.2.trans (last.trans q.room.le)⟩ (hw.2.trans last)
      (fun n o z y => seen n o z ⟨y.1,y.2.trans hw.2⟩)
  have first : s ∈ Set.Icc s (s+3590*j.s.high) := ⟨le_rfl,le_self_add⟩
  have mid₁ : s+3076*j.s.high ∈ Set.Icc s (s+3590*j.s.high) :=
    ⟨le_self_add,add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _⟩
  -- at s both lips and both far pitches are young on the ordinary clock
  have left := row_span (j:=j) (f:=plate j e.y s) (show k-62 ≤ r.L-1 by omega)
    (fun n _ hn => by have := flanks _ first n (by omega) (.inl (by omega)); omega)
    (fun n _ hn => g.paired _ first n (by omega) (by omega))
  have right := row_span (j:=j) (f:=plate j e.y s) (show r.R ≤ k+63 by omega)
    (fun n _ hn => by have := flanks _ first n (by omega) (.inr (by omega)); omega)
    (fun n _ hn => g.paired _ first n (by omega) (by omega))
  have far := gap_ages_long (j:=j) (f:=plate j e.y s) (l:=k-62) (h:=k+63) (by omega)
    (g.pos _ first _ (by omega)) (g.pos _ first _ (by omega)) gap₀
  have ll : (plate j e.y s (r.L-1)).age.on ≤ 500 := by omega
  have rr : (plate j e.y s r.R).age.on ≤ 500 := by omega
  have ml := mid_young size (ll.trans (by decide))
  have mr := mid_young size (rr.trans (by decide))
  have start (n) (lo : k ≤ n+129) (hi : n ≤ k+130) : |mid (plate j e.y s n)| ≤ 1000 := by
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
  have small (w) (hw : w ∈ Set.Icc s (s+3590*j.s.high)) (n) (lo : k ≤ n+129) (hi : n ≤ k+130) :
      |mid (plate j e.y w n)| ≤ 300000 := by
    have on : n < j.s.Q := by omega
    have s₀ := start n lo hi
    have move : |mid (plate j e.y w n)-mid (plate j e.y s n)| ≤ 2*(3590:ℕ)+2 :=
      mid_drift (N:=3590) ((g.life n on).until hw.1 hw.2) size
        (le_trans s₀ (by norm_num)) (by norm_num) (hw.2.trans (by norm_num))
    push_cast at move
    rw [abs_le] at *
    omega
  have loop : Loop j e.y k s (s+3590*j.s.high) := by
    refine ⟨by omega,by omega,le_rfl,size,g.life,g.pos,small,g.paired,fun w hw => ?_,g.apart⟩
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
  have wide := loop.sample
  dsimp only at wide
  rw [same (k-62) (by omega) (.inl (by omega)) (by omega),
    same (k+63) (by omega) (.inr (by omega)) (by omega)] at wide
  exact wide.not_ge gap₁

/-- The observation date leaves room for one wide duel. -/
theorem long_split (len : 1 ≤ r.length) (short : r.length ≤ 21) :
    purged j.A u+349*j.s.high+3590*j.s.high ≤ j.observeAt u r := by
  rw [observeAt,serviceTail,ite_eq_left short]
  change _ ≤ purged j.A u+(r.length:Time)*(2174*j.s.high)+2772*j.s.high+(179*j.s.high+168*j.s.high)
  have one : (1:Time) ≤ (r.length:Time) := by exact_mod_cast len
  calc
    _ = purged j.A u+3939*j.s.high := by ring
    _ ≤ purged j.A u+5293*j.s.high :=
      add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
    _ = purged j.A u+1*(2174*j.s.high)+2772*j.s.high+(179*j.s.high+168*j.s.high) := by ring
    _ ≤ _ := by gcongr
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section

theorem wrap_seam : WrapSeam := by
  intro g j init e req i v a b r rem tip w dark r' shape l hr n idx calm row k kl kr joined gap bad
  have paid := Stage.paid (Assembly.receiver.room g) j
  have q := rem.toUrgent
  have lone := calm.lone rem paid shape (by omega) (by omega) idx row kl kr joined dark
  obtain ⟨start,last⟩ := slot_dates (j:=j) (r:=r') v (by omega) (by omega) idx
  have clip : j.observeAt (slot j v n) r' ≤ j.warmEnd (slot j v n) r' := by
    rw [←observe_end]; exact le_self_add
  have hi := long_split (j:=j) (u:=slot j v n) (rem.wide_opening shape.cover)
    (r'.middle (by omega) (by omega))
  have as : a ≤ purged j.A (slot j v n)+349*j.s.high :=
    le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
      (le_self_add.trans (start.trans (le_self_add.trans le_self_add)))))
  have lips := (bad _ le_rfl hi).1
  refine q.no_young_lip shape.cover l hr kl kr (lone.shorter le_rfl hi le_self_add) as
    (hi.trans (clip.trans last)) (fun n o t y => calm.outside n o t ⟨y.1,y.2.trans (hi.trans clip)⟩)
    (by omega) (gap _ ⟨le_self_add,le_self_add.trans hi⟩) (gap _ ⟨le_self_add.trans le_self_add,?_⟩)
  exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans hi

/-- The seam clocks from the rim bound alone. -/
theorem long_clocks (h : Stage.RimBound) : LongClocks := long_clocks_of h wrap_seam

/-- relight's exact statement with the seam input replaced by the rim bound. -/
theorem actual_of_rim (one : TracesL) (two : Stage.RimBound) (three : NearTipL) (four : WideStrike) :
    actualOn ‹_› := actual_of_long one (long_clocks two) three four
end
end Gacs.Paper.Frontier.GTargets
