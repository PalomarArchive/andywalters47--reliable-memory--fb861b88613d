module

public import Mine.ShoreStill
public import Mine.ShoreFace
public import Mine.NearQuiet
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

/-! No forged member in a dark full stretch, for an opening 22 pitches or more from both ends, from the one
statement about clocks near an end that is not proved: `EndDuel`. Ported from `Mine/TracesDoom` and `Mine/FrameSeam`. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.Chain
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

/-- `Loop` with 21 pitches behind each tip in place of 129, and quiet ends. -/
structure NearLoop {p : Design} {d : ℝ} (j : Stage p d) (x : ℤ) (k : ℕ) (a b : Time) : Prop where
  L : 21 ≤ k
  R : k+23 ≤ j.s.Q
  span : a+3590*j.s.high ≤ b
  range : 2000000 < j.s.U
  life : ∀ n < j.s.Q, MemberRun j.A (Seventeen.baseAt j.A x n) a b
  pos : ∀ w ∈ Set.Icc a b, ∀ n < j.s.Q, (plate j x w n).addr.val = n
  small : ∀ w ∈ Set.Icc a b, ∀ n < j.s.Q, k ≤ n+129 → n ≤ k+130 → |mid (plate j x w n)| ≤ 300000
  paired : ∀ w ∈ Set.Icc a b, ∀ n, n+1 < j.s.Q → n ≠ k → joint j.A x w n
  ready : ∀ w ∈ Set.Icc a b, Matched (plate j x w k) (plate j x w (k+1)) true
  apart : ∀ w ∈ Set.Icc a b, ¬joint j.A x w k
  quiet : ∀ w ∈ Set.Icc a b, ∀ r, edgeLen j k r < 127 → quietEnd j x r w

/-- `Shore.sample` on centred ages: after 3076 dwells a lone open pair near an end has its two arm ends
further apart in height than in pitches, also while the row straddles the final tick. -/
def EndDuel : Prop :=
  ∀ {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {k : ℕ} {a b : Time}, NearLoop j x k a b →
    let u := a+3076*j.s.high
    ((armLen j k true+armLen j k false+1:ℕ):ℤ) <
      |axisM (plate j x u (k-armLen j k true))-axisM (plate j x u (k+1+armLen j k false))|
end
end Gacs.Paper.Frontier.Stage.Chain

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15 Chain
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n : ℕ} {a b c s t u v w z X : Time}
  {e : j.RecoveryWindow} {r : Rims j.s}

/-- The clocks of any two pitches on either side of the opening, at every date after the damage. -/
theorem Urgent.shore_gap (q : e.Urgent i v a b) (f : funded j.s) (cover : e.contained r)
    (wide : r.L+1 ≤ r.R) (l : 3 ≤ r.L) (h : r.R+3 ≤ j.s.Q) (size : 900000000000 ≤ j.s.Q)
    (late : 300000000002*j.s.high < b)
    (last : t ≤ v+60000000*j.s.high) (seen : e.planted r a t) (from₀ : v+23*j.s.high ≤ t)
    (lo : m+2 ≤ r.L) (hi : r.R+1 ≤ n) (on : n < j.s.Q) :
    |axis (plate j e.y t m)-axis (plate j e.y t n)| ≤ (n:ℤ)-m := by
  obtain ⟨X,c⟩ := q.calendar late
  have xt : X+23*j.s.high ≤ t := (add_le_add_left c.before.le _).trans from₀
  have mid := rim_bound f (q.shore_frame f cover wide l h size c last seen xt) t ⟨le_self_add.trans xt,le_rfl⟩
  have kept (n) (on : n < j.s.Q) (out : n < r.L ∨ r.R ≤ n) : Kept e n t :=
    q.kept f cover c last seen ⟨on,out⟩ ((le_self_add.trans xt).trans le_self_add) le_rfl
  have tied (n) (on : n+1 < j.s.Q) (out : n+1 < r.L ∨ r.R ≤ n) : joint j.A e.y t n :=
    q.kept_joint f cover c last seen on out ((le_self_add.trans xt).trans le_self_add) le_rfl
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

/-- A full constant stretch of a dark strike has one open pair; every other pair is joined. -/
theorem Urgent.bay_lone_seam (q : e.Urgent i v a b) (f : funded j.s) (lane : e.Bay r)
    (h : Support.Fixed j e.y r c g) (start : dawn j v ≤ c)
    (last : g ≤ v+60000000*j.s.high) (seen : e.planted r a g)
    (full : ∀ k < j.s.Q, member j.A (Seventeen.baseAt j.A e.y k) c)
    (cs : c+349*j.s.high ≤ s) (st : s ≤ t) (tg : t+2*j.s.high ≤ g) (dark : ¬e.lit v) :
    ∃ k, r.L ≤ k+1 ∧ k < r.R ∧ Alone j e.y k s t := by
  have l := lane.l
  have hr := lane.h
  have l₀ : 0 < r.L := by omega
  have h₀ : r.R < j.s.Q := by omega
  have ct : c ≤ t := (le_self_add.trans cs).trans st
  have tg' : t ≤ g := le_self_add.trans tg
  have vc : v+200*j.s.high ≤ c :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans start
  have ac : a ≤ c := le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
    (le_self_add.trans start)))
  obtain ⟨D,hD⟩ := exists_add_of_le ((dawn_late j v).trans start)
  have pu : purged j.A (v+45490*j.s.high+D) = c := by
    rw [hD]; change v+45490*j.s.high+D+5700*j.s.high = _; ring
  have row : e.occupied c g := fun k on => h.run on ⟨le_rfl,h.order⟩ (full k on)
  have placed (t) (ht : t ∈ Set.Icc c g) (m) (hm : m < j.s.Q) :
      (Seventeen.row j.A e.y t m).kind = .member ∧
        (Seventeen.row j.A e.y t m).addr.val = (m:ℤ) := by
    have live := (row m hm).live t ht
    exact ⟨live,h.stay.aligned m hm t ht.1 ht.2 live⟩
  have flanks (m) (hm : m+1 < j.s.Q) (o : m+1 < r.L ∨ r.R ≤ m) (w) (hw : w ∈ Set.Icc c g) :
      joint j.A e.y w m :=
    q.ridge_joint f lane.cover hm o ⟨ac.trans hw.1,hw.2.trans (last.trans q.room.le)⟩
      (fun n o w' y => seen n o w' ⟨y.1,y.2.trans hw.2⟩)
  obtain ⟨z,hz,k,on,cut⟩ : ∃ z ∈ Set.Icc t (t+2*j.s.high), ∃ k, k+1 < j.s.Q ∧
      ¬joint j.A e.y z k := by
    by_contra! all
    refine dark (q.lit_at f lane.cover l₀ h₀ (vc.trans ct) (tg.trans last) (ac.trans ct)
      (fun n o w y => seen n o w ⟨y.1,y.2.trans tg⟩) fun z hz => ?_)
    have date : z ∈ Set.Icc c g := ⟨ct.trans hz.1,hz.2.trans tg⟩
    refine ⟨⟨⟨fun m hm => by simp [(placed z date m hm).1,Kind.live],fun m hm => all z hz m hm⟩,
      fun m hm => ?_⟩,placed z date⟩
    rw [Twelve.index,(placed z date m hm).2,Int.emod_eq_of_lt (by omega) (by omega)]
  have zg : z ≤ g := hz.2.trans tg
  have cz : c ≤ z := ct.trans hz.1
  have kl : r.L ≤ k+1 := by
    by_contra! o
    exact cut (flanks k on (.inl o) z ⟨cz,zg⟩)
  have kr : k < r.R := by
    by_contra! o
    exact cut (flanks k on (.inr o) z ⟨cz,zg⟩)
  have apart (w) (lo : c+41*j.s.high ≤ w) (hi : w ≤ z) : ¬joint j.A e.y w k :=
    fun meet => cut (row.lock f on lo hi zg meet)
  have early : c+41*j.s.high ≤ c+349*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have cg : c+349*j.s.high ≤ g := cs.trans (st.trans tg')
  have all (w) (hw : w ∈ Set.Icc s t) (m) (hm : m+1 < j.s.Q) (ne : m ≠ k) : joint j.A e.y w m := by
    have cw : c ≤ w := (le_self_add.trans cs).trans hw.1
    by_cases o : m+1 < r.L ∨ r.R ≤ m
    · exact flanks m hm o w ⟨cw,hw.2.trans tg'⟩
    have solo := RecoveryWindow.occupied.single_early (e:=e) (r:=r) (u:=v+45490*j.s.high+D) (z:=g)
      (k:=k) (n:=m) (by rw [pu]; exact row) f l₀ h₀ (by rw [pu]; exact h.safe) (by rw [pu]; exact h.stay)
      (by rw [pu]; exact cg) kl kr
      (fun w hw => by
        rw [pu] at hw
        exact apart w hw.1 (hw.2.trans (cs.trans (st.trans hz.1)))) (by omega) (by omega) ne
    rw [pu] at solo
    exact solo w ⟨cs.trans hw.1,hw.2.trans tg'⟩
  refine ⟨k,kl,kr,by omega,by omega,
    fun m hm => (row m hm).during (le_self_add.trans cs) st tg',
    fun w hw m hm => (placed w ⟨(le_self_add.trans cs).trans hw.1,hw.2.trans tg'⟩ m hm).2,all,
    fun w hw => apart w (early.trans (cs.trans hw.1)) (hw.2.trans hz.1),fun w hw => ?_⟩
  exact q.seam_hue lane.cover seen l₀ h₀ on
    ⟨ac.trans ((le_self_add.trans cs).trans hw.1),hw.2.trans tg'⟩ (last.trans q.room.le) (all w hw)

/-- A lone seam with a young lip cannot keep the rim bound at its first date and 3076 dwells later. -/
theorem Urgent.bay_no_young_lip (duel : EndDuel) (q : e.Urgent i v a b) (f : funded j.s) (lane : e.Bay r)
    (kl : r.L ≤ k+1) (kr : k < r.R)
    (g : Alone j e.y k s (s+3590*j.s.high)) (as : a ≤ s) (start₀ : v+22*j.s.high ≤ s)
    (last : s+3590*j.s.high ≤ v+60000000*j.s.high) (seen : e.planted r a (s+3590*j.s.high))
    (lip : (plate j e.y s (r.L-1)).age.on ≤ 28 ∨ (plate j e.y s r.R).age.on ≤ 28)
    (gap₀ : |axis (plate j e.y s (k-armLen j k true))-axis (plate j e.y s (k+1+armLen j k false))| ≤
      ((armLen j k true+armLen j k false+1:ℕ):ℤ))
    (gap₁ : |axis (plate j e.y (s+3076*j.s.high) (k-armLen j k true))-
      axis (plate j e.y (s+3076*j.s.high) (k+1+armLen j k false))| ≤
        ((armLen j k true+armLen j k false+1:ℕ):ℤ)) : False := by
  have cover := lane.cover
  have l := lane.l
  have h := lane.h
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
    q.long_young cover ⟨on,out⟩ ⟨as.trans hw.1,hw.2.trans (last.trans q.room.le)⟩ (hw.2.trans last)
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
    refine ⟨by omega,by omega,le_rfl,size,g.life,g.pos,small,g.paired,fun w hw => ?_,g.apart,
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

/-- `dry` for a dark strike: there is no full constant stretch of 4000 dwells at all. -/
theorem Urgent.bay_settled_dry (duel : EndDuel) (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (lane : e.Bay r) (some₀ : r.L+1 ≤ r.R)
    (last : t ≤ v+60000000*j.s.high) (seen : e.planted r a t) (dark : ¬e.lit v) :
    e.settledDry r (dawn j v) t := by
  intro c g dc gt long h full z hz k _ _ _
  have l := lane.l
  have hr := lane.h
  have seen' : e.planted r a g := fun n o w y => seen n o w ⟨y.1,y.2.trans gt⟩
  have last' := gt.trans last
  have ac : a ≤ c := le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
    (le_self_add.trans dc)))
  have c₀ : c ≤ c+390*j.s.high := le_self_add
  have cg : c+390*j.s.high ≤ g := hz.1.trans hz.2
  have far {s t : Time} (st : s ≤ t) : c+s*j.s.high ≤ c+t*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right st zero_le) _
  have e₁ : c+390*j.s.high+3590*j.s.high = c+3980*j.s.high := by ring
  have e₂ : c+390*j.s.high+3076*j.s.high = c+3466*j.s.high := by ring
  have end₁ : c+390*j.s.high+3590*j.s.high ≤ g := by rw [e₁]; exact (far (by norm_num)).trans long
  obtain ⟨n,nl,nr,lone⟩ := q.bay_lone_seam f lane h dc last' seen' full
    (s:=c+390*j.s.high) (t:=c+390*j.s.high+3590*j.s.high) (far (by norm_num)) le_self_add (by
      rw [e₁,add_assoc,←add_mul]
      exact (far (by norm_num)).trans long) dark
  have late := q.late_start f init big
  have reachL : armLen j n true = min 62 n := rfl
  have reachR : armLen j n false = min 62 (j.s.Q-2-n) := rfl
  have width := r.middle (by omega) (by omega)
  unfold delta at width
  have nL := lone.L
  have nR := lone.R
  have from₀ (w) (hw : w ∈ Set.Icc c g) : v+23*j.s.high ≤ w :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans (dc.trans hw.1)
  have gap (w) (hw : w ∈ Set.Icc c g) :
      |axis (plate j e.y w (n-armLen j n true))-axis (plate j e.y w (n+1+armLen j n false))| ≤
        ((armLen j n true+armLen j n false+1:ℕ):ℤ) := by
    refine (q.shore_gap f lane.cover some₀ (by omega) (by omega) (Stage.settled_width j big) late
      (hw.2.trans last') (fun n o z y => seen' n o z ⟨y.1,y.2.trans hw.2⟩) (from₀ w hw)
      (by omega) (by omega) (by omega)).trans ?_
    omega
  have seen₁ : e.planted r a (c+390*j.s.high+3590*j.s.high) := fun n o z y => seen' n o z ⟨y.1,y.2.trans end₁⟩
  have base : v+22*j.s.high ≤ c+390*j.s.high :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans (dc.trans c₀)
  have gap₁ := gap (c+390*j.s.high+3076*j.s.high)
    ⟨c₀.trans le_self_add,by rw [e₂]; exact (far (by norm_num)).trans long⟩
  by_cases lip : (plate j e.y (c+390*j.s.high) (r.L-1)).age.on ≤ 28 ∨ (plate j e.y (c+390*j.s.high) r.R).age.on ≤ 28
  · exact q.bay_no_young_lip duel f lane nl nr lone (ac.trans c₀) base (end₁.trans last') seen₁ lip (gap _ ⟨c₀,cg⟩) gap₁
  push Not at lip
  refine q.no_near_clock lane.cover.near_clear (by omega) (by omega) nl nr lone (ac.trans c₀) (end₁.trans last') seen₁
    ⟨q.near_young_of_lips lane.cover.near_clear (by omega) (by omega) nl nr lone (ac.trans c₀) (end₁.trans last') seen₁
      lip.1 lip.2,fun w hw s _ => ?_,gap₁⟩
  have on : (if s then 0 else j.s.Q-1) < j.s.Q := by split <;> omega
  exact q.quiet_end f s ⟨base.trans hw.1,hw.2.trans (end₁.trans last')⟩ ((lone.life _ on).live w hw) (lone.pos w hw _ on)
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.bay_settled_dry
