module

public import Mine.NearLadder
public import Mine.NearInput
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

/-! A held slot near an end whose opening keeps two pitches clear of the end: its one open pair is excluded by
clock facts read at the two ends of the ladder. Ported from `Mine/SeamYoung` and `Mine/LongClock` with 21 pitches
behind each tip in place of 45 and 129. -/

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

/-- `Lone` with 21 pitches behind each tip. -/
structure Alone (j : Stage p d) (x : ℤ) (k : ℕ) (s t : Time) : Prop where
  L : 21 ≤ k
  R : k+23 ≤ j.s.Q
  life : ∀ n < j.s.Q, MemberRun j.A (Seventeen.baseAt j.A x n) s t
  pos : ∀ w ∈ Set.Icc s t, ∀ n < j.s.Q, (Seventeen.row j.A x w n).addr.val = (n:ℤ)
  paired : ∀ w ∈ Set.Icc s t, ∀ n, n+1 < j.s.Q → n ≠ k → joint j.A x w n
  apart : ∀ w ∈ Set.Icc s t, ¬joint j.A x w k
  hue : ∀ w ∈ Set.Icc s t,
    (Seventeen.row j.A x w k).color = (Seventeen.row j.A x w (k+1)).color

theorem gap_ages_near {f : ℕ → Cell j.s} {l h w : ℕ} (far : h = l+w)
    (pl : (f l).addr.val = (l:ℤ)) (ph : (f h).addr.val = (h:ℤ))
    (fit : |axis (f l)-axis (f h)| ≤ (w:ℤ)) :
    (f l).age.on ≤ (f h).age.on+w ∧ (f h).age.on ≤ (f l).age.on+w := by
  unfold axis Seventeen.height centerDist at fit
  rw [pl,ph] at fit
  subst far
  rw [abs_le] at fit
  simp only [abs_eq_max_neg] at fit
  push_cast at fit
  omega

/-- What the clocks have to show at a seam near an end: no pitch on the final tick for two dwells from s, no
mark coming in from outside an end that the ladder's marks can reach, and the two ladder ends no further apart in height than in
pitches at one reading 3076 dwells later. -/
structure NearClock (j : Stage p d) (x : ℤ) (k : ℕ) (s : Time) : Prop where
  young : ∀ w ∈ Set.Ico s (s+2*j.s.high), ∀ n < j.s.Q, (plate j x w n).age.on < j.s.U-1
  quiet : ∀ w ∈ Set.Icc s (s+3590*j.s.high), ∀ r, edgeLen j k r < 127 → quietEnd j x r w
  gap : let c := plate j x (s+3076*j.s.high)
    |axis (c (k-armLen j k true))-axis (c (k+1+armLen j k false))| ≤
      ((armLen j k true+armLen j k false+1:ℕ):ℤ)

/-- A pitch outside the opening keeps the colour it had before the strike. -/
theorem Urgent.near_kept_hue (q : e.Urgent i v a b) (cover : e.nearClear r) (seen : e.planted r a z)
    (fl : flank (j:=j) r k) (date : w ∈ Set.Icc a z) (stop : z ≤ e.v) :
    (Seventeen.row j.A e.y w k).color = (Seventeen.row j.A e.y a k).color := by
  let y := Nineteen.place j.s e.y k
  have run := q.near_standing cover fl ⟨date.1,date.2.trans stop⟩
    (fun n g t h => seen n g t ⟨h.1,h.2.trans date.2⟩)
  obtain ⟨p⟩ := PairGrid.build j.ground.regular.finite y y run.first
  have bit := j.earlier_bit p run j.retained (n:=p.n) le_rfl
  rw [p.last] at bit
  exact bit

/-- The two sides of a lone seam have one colour. -/
theorem Urgent.near_seam_hue (q : e.Urgent i v a b) (cover : e.nearClear r) (seen : e.planted r a z)
    (l : 0 < r.L) (h : r.R < j.s.Q) (on : k+1 < j.s.Q) (date : w ∈ Set.Icc a z) (stop : z ≤ e.v)
    (joined : ∀ m, m+1 < j.s.Q → m ≠ k → joint j.A e.y w m) :
    (Seventeen.row j.A e.y w k).color = (Seventeen.row j.A e.y w (k+1)).color := by
  have old := (q.land.base a ⟨le_rfl,le_self_add.trans q.land.near.le⟩).1.1.1.2
  obtain ⟨lo,hi⟩ := seam_hues on joined
  have ll := q.near_kept_hue cover seen (k:=0) (by unfold flank; omega) date stop
  have rr := q.near_kept_hue cover seen (k:=j.s.Q-1) (by unfold flank; omega) date stop
  refine lo.symm.trans (ll.trans ((Chain.linked_hue (j:=j) (m:=0) (n:=j.s.Q-1) (Nat.zero_le _) ?_).trans
    (rr.symm.trans hi.symm)))
  exact fun n _ n₁ => old n (by change n+1 < j.s.Q; omega)

/-- If both lips of the opening are past tick 28 at s, no pitch is on the final tick for two dwells. -/
theorem Urgent.near_young_of_lips (q : e.Urgent i v a b) (cover : e.nearClear r)
    (l : 2 ≤ r.L) (h : r.R+2 ≤ j.s.Q) (kl : r.L ≤ k+1) (kr : k < r.R)
    (g : Alone j e.y k s (s+3590*j.s.high)) (as : a ≤ s)
    (last : s+3590*j.s.high ≤ v+60000000*j.s.high) (seen : e.planted r a (s+3590*j.s.high))
    (left : 28 < (plate j e.y s (r.L-1)).age.on) (right : 28 < (plate j e.y s r.R).age.on) :
    ∀ w ∈ Set.Ico s (s+2*j.s.high), ∀ n < j.s.Q, (plate j e.y w n).age.on < j.s.U-1 := by
  have width := r.middle (by omega) (by omega)
  unfold delta at width
  have big := q.core.size
  have flanks (w) (hw : w ∈ Set.Icc s (s+3590*j.s.high)) (n) (on : n < j.s.Q)
      (out : n < r.L ∨ r.R ≤ n) : (plate j e.y w n).age.on+4*j.s.Q < j.s.U :=
    q.near_age cover ⟨on,out⟩ ⟨as.trans hw.1,hw.2.trans (last.trans q.room.le)⟩ (hw.2.trans last)
      (fun n o z y => seen n o z ⟨y.1,y.2.trans hw.2⟩)
  intro w hw
  have more : s+2*j.s.high ≤ s+3590*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have date : w ∈ Set.Icc s (s+3590*j.s.high) := ⟨hw.1,hw.2.le.trans more⟩
  have lip (n) (on : n < j.s.Q) (out : n < r.L ∨ r.R ≤ n) :
      (plate j e.y s n).age.on ≤ (plate j e.y w n).age.on+(2*2+2) :=
    (drift_short (N:=2) ((g.life n on).until date.1 date.2)
      (fun z hz => by
        have : (plate j e.y z n).age.on+4*j.s.Q < j.s.U :=
          flanks z ⟨hz.1,hz.2.trans date.2⟩ n on out
        change (plate j e.y z n).age.on < _
        omega) (by exact_mod_cast hw.2.le)).1
  have ll := lip (r.L-1) (by omega) (.inl (by omega))
  have rr := lip r.R (by omega) (.inr le_rfl)
  have cl := flanks w date (r.L-1) (by omega) (.inl (by omega))
  have cr := flanks w date r.R (by omega) (.inr le_rfl)
  have lo (m : ℕ) (hm : r.L-1+m ≤ k) :
      (plate j e.y w (r.L-1+m)).age.on ≤ (plate j e.y w (r.L-1)).age.on+m ∧
      (plate j e.y w (r.L-1)).age.on ≤ (plate j e.y w (r.L-1+m)).age.on+m := by
    induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨a₀,a₁⟩ := ih (by omega)
      have near := layer_near (same_layer (g.paired w date (r.L-1+m) (by omega) (by omega))
        (by change 0 < (plate j e.y w _).age.on; omega)
        (by change (plate j e.y w _).age.on < _; omega))
      change (plate j e.y w (r.L-1+m)).age.on ≤ (plate j e.y w (r.L-1+m+1)).age.on+1 ∧
        (plate j e.y w (r.L-1+m+1)).age.on ≤ (plate j e.y w (r.L-1+m)).age.on+1 at near
      rw [show r.L-1+(m+1) = r.L-1+m+1 by omega]
      omega
  have hi (m : ℕ) (hm : k+1+m ≤ r.R) :
      (plate j e.y w (r.R-m)).age.on ≤ (plate j e.y w r.R).age.on+m ∧
      (plate j e.y w r.R).age.on ≤ (plate j e.y w (r.R-m)).age.on+m := by
    induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨a₀,a₁⟩ := ih (by omega)
      have link := g.paired w date (r.R-(m+1)) (by omega) (by omega)
      unfold joint at link
      rw [show r.R-(m+1)+1 = r.R-m by omega] at link
      have near := layer_near (same_layer (Thirteen.swap _ _ _ link)
        (by change 0 < (plate j e.y w _).age.on; omega)
        (by change (plate j e.y w _).age.on < _; omega))
      change (plate j e.y w (r.R-m)).age.on ≤ (plate j e.y w (r.R-(m+1))).age.on+1 ∧
        (plate j e.y w (r.R-(m+1))).age.on ≤ (plate j e.y w (r.R-m)).age.on+1 at near
      omega
  intro n on
  by_cases out : n < r.L ∨ r.R ≤ n
  · have := flanks w date n on out
    omega
  rcases le_or_gt n k with c|c
  · have := (lo (n-(r.L-1)) (by omega)).1
    rw [show r.L-1+(n-(r.L-1)) = n by omega] at this
    omega
  have := (hi (r.R-n) (by omega)).1
  rw [show r.R-(r.R-n) = n by omega] at this
  omega

namespace Alone
variable (q : Alone j x k s t)
include q

theorem shorter (l : s ≤ a) (h : b ≤ t) (ab : a ≤ b) : Alone j x k a b :=
  ⟨q.L,q.R,fun n hn => (q.life n hn).during l ab h,fun w hw => q.pos w ⟨l.trans hw.1,hw.2.trans h⟩,
    fun w hw => q.paired w ⟨l.trans hw.1,hw.2.trans h⟩,
    fun w hw => q.apart w ⟨l.trans hw.1,hw.2.trans h⟩,fun w hw => q.hue w ⟨l.trans hw.1,hw.2.trans h⟩⟩

/-- The two halves of the row, each one age per pitch, when no pitch is on the final tick. -/
theorem half (hw : w ∈ Set.Icc s t) (low : ∀ n < j.s.Q, (plate j x w n).age.on < j.s.U-1)
    (mn : m ≤ n) (on : n < j.s.Q) (side : n ≤ k ∨ k < m) :
    (plate j x w m).age.on ≤ (plate j x w n).age.on+(n-m) ∧
    (plate j x w n).age.on ≤ (plate j x w m).age.on+(n-m) :=
  row_span (j:=j) (f:=plate j x w) mn (fun l _ h => low l (by omega))
    (fun l _ _ => q.paired w hw l (by omega) (by omega))

theorem shore (len : s+3590*j.s.high ≤ t) (size : 2000000 < j.s.U)
    (low : ∀ w ∈ Set.Icc s t, ∀ n < j.s.Q, (plate j x w n).age.on < j.s.U-1)
    (near : ∀ w ∈ Set.Icc s t, let f := plate j x w
      (f k).age.on ≤ (f (k+1)).age.on+300100 ∧ (f (k+1)).age.on ≤ (f k).age.on+300100)
    (quiet : ∀ w ∈ Set.Icc s t, ∀ r, edgeLen j k r < 127 → quietEnd j x r w) :
    Shore j x k s t := by
  have R := q.R
  refine ⟨q.L,q.R,len,size,q.life,q.pos,low,q.paired,fun w hw => ?_,q.apart,near,quiet⟩
  have lk : k < j.s.Q := by omega
  have rk : k+1 < j.s.Q := by omega
  refine ⟨j.registered ((q.life _ lk).live _ hw),j.registered ((q.life _ rk).live _ hw),?_,q.hue w hw⟩
  have h₀ := q.pos w hw k lk
  have h₁ := q.pos w hw (k+1) rk
  change (Seventeen.row j.A x w (k+1)).addr.val = (Seventeen.row j.A x w k).addr.val+sign true
  rw [h₀,h₁]
  simp [sign]

/-- At an age-zero call every inner port shows an age far from the final tick. -/
theorem zero_ports (size : 2000000 < j.s.U) (hw : w ∈ Set.Icc s t)
    (low : ∀ n < j.s.Q, (plate j x w n).age.on < j.s.U-1)
    (near : let f := plate j x w
      (f k).age.on ≤ (f (k+1)).age.on+300100 ∧ (f (k+1)).age.on ≤ (f k).age.on+300100)
    (on : m < j.s.Q) (zero : (plate j x w m).age.on = 0) :
    earlyPortsOn (j.readControl (Nineteen.place j.s x m) w) := by
  have across (l) (hl : l+1 < j.s.Q) :
      (plate j x w l).age.on ≤ (plate j x w (l+1)).age.on+300100 ∧
      (plate j x w (l+1)).age.on ≤ (plate j x w l).age.on+300100 := by
    by_cases eq : l = k
    · subst eq; exact near
    have := q.half hw low (show l ≤ l+1 by omega) hl (by omega)
    omega
  intro r open₀
  let y := Nineteen.place j.s x m
  let c := j.readControl y w
  have l := q.life m on
  have mid : (m:ℤ) ≠ endAddr j.s r := by
    intro eq
    apply open₀
    change index (plate j x w m).toHead = _
    rw [index,show (plate j x w m).addr.val = (m:ℤ) from q.pos w hw m on,
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast on),eq]
  have peer : ∃ n, n < j.s.Q ∧ Gap15.near j.A y r = Nineteen.place j.s x n ∧
      (plate j x w n).age.on ≤ (plate j x w m).age.on+300100 := by
    cases r
    · cases m with
      | zero => exact False.elim (mid rfl)
      | succ m => exact ⟨m,Nat.lt_of_succ_lt on,(j.pitch_next x m).2,(across m on).1⟩
    change (m:ℤ) ≠ (j.s.Q:ℤ)-1 at mid
    have next : m+1 < j.s.Q := by omega
    exact ⟨m+1,next,(j.pitch_next x m).1,(across m next).2⟩
  obtain ⟨n,hn,eq,nearby⟩ := peer
  have p₀ := (q.life n hn).live w hw
  change member j.A (Nineteen.place j.s x n) w at p₀
  rw [←eq] at p₀
  have port : c.side r = j.cell (j.h (Gap15.near j.A y r) w) :=
    (j.contact_at (l.live _ hw) p₀ (l.tests _ hw)).2
  change 2*(c.side r).2.repair.age.on < _
  rw [port,eq]
  change 2*(plate j x w n).age.on < j.s.U
  omega

/-- No pitch reaches the final tick, if none is there for two dwells, the two halves start within 100000
ages and one pitch on each side of the seam has a margin of 100 ages throughout. -/
theorem stay_low_long (size : 2000000 < j.s.U) (short : t ≤ s+3590*j.s.high)
    (first : ∀ w ∈ Set.Ico s (s+2*j.s.high), ∀ n < j.s.Q, (plate j x w n).age.on < j.s.U-1)
    (near : let f := plate j x s
      (f k).age.on ≤ (f (k+1)).age.on+100000 ∧ (f (k+1)).age.on ≤ (f k).age.on+100000)
    (cap : ∀ w ∈ Set.Icc s t, ∀ n < j.s.Q, (∀ n < j.s.Q, (plate j x w n).age.on < j.s.U-1) →
      (plate j x w n).age.on+100 < j.s.U) :
    ∀ w ∈ Set.Icc s t, (∀ n < j.s.Q, (plate j x w n).age.on < j.s.U-1) ∧
      (let f := plate j x w
      (f k).age.on ≤ (f (k+1)).age.on+300100 ∧ (f (k+1)).age.on ≤ (f k).age.on+300100) := by
  have R := q.R
  have close (w) (hw : w ∈ Set.Icc s t)
      (low : ∀ z ∈ Set.Icc s w, ∀ n < j.s.Q, (plate j x z n).age.on < j.s.U-1) :
      let f := plate j x w
      (f k).age.on ≤ (f (k+1)).age.on+300100 ∧ (f (k+1)).age.on ≤ (f k).age.on+300100 := by
    have move (n) (hn : n < j.s.Q) := drift_short (N:=3590) ((q.life n hn).until hw.1 hw.2)
      (fun z hz => low z hz n hn) (hw.2.trans (by exact_mod_cast short))
    have l : (plate j x s k).age.on ≤ (plate j x w k).age.on+(2*3590+2) ∧
      (plate j x w k).age.on ≤ (plate j x s k).age.on+(2*3590+2) := move k (by omega)
    have h : (plate j x s (k+1)).age.on ≤ (plate j x w (k+1)).age.on+(2*3590+2) ∧
      (plate j x w (k+1)).age.on ≤ (plate j x s (k+1)).age.on+(2*3590+2) := move (k+1) (by omega)
    dsimp only at near ⊢
    omega
  have low : ∀ w ∈ Set.Icc s t, ∀ n < j.s.Q, (plate j x w n).age.on < j.s.U-1 := by
    intro w hw
    refine row_induction (g:=j.h) (grid p.qread j.w j.n)
      (fun c => ∀ n < j.s.Q, (j.A.F (c (Nineteen.place j.s x n))).age.on < j.s.U-1) ?_ hw
    intro w hw prev
    rcases lt_or_ge w (s+2*j.s.high) with early|late
    · exact first w ⟨hw.1,early⟩
    intro n hn
    obtain ⟨c,sc,cw,_,call⟩ := ((q.life n hn).until hw.1 hw.2).latest late
    have hc : c ∈ Set.Icc s t := ⟨sc,cw.le.trans hw.2⟩
    have lowc : ∀ n < j.s.Q, (plate j x c n).age.on < j.s.U-1 := prev c ⟨sc,cw⟩
    have nearc := close c hc (fun z hz => prev z ⟨hz.1,hz.2.trans_lt cw⟩)
    have step := clock_limit (j:=j) (j.physical (atTime j.h c) (Nineteen.place j.s x n) _ call)
      ((q.life n hn).live c hc) ((q.life n hn).live w hw) (lowc n hn)
      (fun zero => q.zero_ports size hc lowc nearc hn zero)
    have room := cap c hc n hn lowc
    change (j.A.F (j.h (Nineteen.place j.s x n) w)).age.on ≤ (plate j x c n).age.on+1 at step
    change (j.A.F (j.h (Nineteen.place j.s x n) w)).age.on < _
    omega
  exact fun w hw => ⟨low w hw,close w hw fun z hz => low z ⟨hz.1,hz.2.trans hw.2⟩⟩
end Alone

/-- A lone seam cannot meet the clock facts: the library's duel would close it. -/
theorem Urgent.no_near_clock (q : e.Urgent i v a b) (cover : e.nearClear r)
    (l : 2 ≤ r.L) (h : r.R+2 ≤ j.s.Q) (kl : r.L ≤ k+1) (kr : k < r.R)
    (g : Alone j e.y k s (s+3590*j.s.high)) (as : a ≤ s)
    (last : s+3590*j.s.high ≤ v+60000000*j.s.high) (seen : e.planted r a (s+3590*j.s.high))
    (c : NearClock j e.y k s) : False := by
  have width := r.middle (by omega) (by omega)
  unfold delta at width
  have big := q.core.size
  have reachL : armLen j k true = min 62 k := rfl
  have reachR : armLen j k false = min 62 (j.s.Q-2-k) := rfl
  have gL := g.L
  have gR := g.R
  have size : 2000000 < j.s.U := by
    have := q.initial_age (t:=b) ⟨le_self_add.trans q.land.near.le,le_rfl⟩ (k:=0) (by omega)
    omega
  have flanks (w) (hw : w ∈ Set.Icc s (s+3590*j.s.high)) (n) (on : n < j.s.Q)
      (out : n < r.L ∨ r.R ≤ n) : (plate j e.y w n).age.on+4*j.s.Q < j.s.U :=
    q.near_age cover ⟨on,out⟩ ⟨as.trans hw.1,hw.2.trans (last.trans q.room.le)⟩ (hw.2.trans last)
      (fun n o z y => seen n o z ⟨y.1,y.2.trans hw.2⟩)
  have cap (w) (hw : w ∈ Set.Icc s (s+3590*j.s.high)) (n) (on : n < j.s.Q)
      (low : ∀ n < j.s.Q, (plate j e.y w n).age.on < j.s.U-1) :
      (plate j e.y w n).age.on+100 < j.s.U := by
    by_cases out : n < r.L ∨ r.R ≤ n
    · have := flanks w hw n on out
      omega
    rcases le_or_gt n k with c|c
    · have := flanks w hw (r.L-1) (by omega) (.inl (by omega))
      have := g.half hw low (m:=r.L-1) (n:=n) (by omega) on (.inl c)
      omega
    have := flanks w hw r.R (by omega) (.inr le_rfl)
    have := g.half hw low (m:=n) (n:=r.R) (by omega) (by omega) (.inr c)
    omega
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have order : s ≤ s+3590*j.s.high := le_self_add
  have first : s ∈ Set.Icc s (s+3590*j.s.high) := ⟨le_rfl,order⟩
  have mid : s+3076*j.s.high ∈ Set.Icc s (s+3590*j.s.high) :=
    ⟨le_self_add,add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _⟩
  have low₀ := c.young s ⟨le_rfl,lt_add_of_pos_right _ (by positivity)⟩
  -- the two lips move little, and are close at the reading
  have lip (n) (on : n < j.s.Q) (out : n < r.L ∨ r.R ≤ n) :
      (plate j e.y s n).age.on ≤ (plate j e.y (s+3076*j.s.high) n).age.on+(2*3076+2) ∧
      (plate j e.y (s+3076*j.s.high) n).age.on ≤ (plate j e.y s n).age.on+(2*3076+2) :=
    drift_short (N:=3076) ((g.life n on).until mid.1 mid.2)
      (fun w hw => by
        have : (plate j e.y w n).age.on+4*j.s.Q < j.s.U :=
          flanks w ⟨hw.1,hw.2.trans mid.2⟩ n on out
        change (plate j e.y w n).age.on < _
        omega) (by norm_num)
  have far := gap_ages_near (j:=j) (f:=plate j e.y (s+3076*j.s.high)) (l:=k-armLen j k true) (h:=k+1+armLen j k false)
    (w:=armLen j k true+armLen j k false+1) (by omega)
    (g.pos _ mid _ (by omega)) (g.pos _ mid _ (by omega)) c.gap
  have near₀ : (plate j e.y (s+3076*j.s.high) (r.L-1)).age.on ≤
      (plate j e.y (s+3076*j.s.high) r.R).age.on+300 ∧
      (plate j e.y (s+3076*j.s.high) r.R).age.on ≤
      (plate j e.y (s+3076*j.s.high) (r.L-1)).age.on+300 := by
    have fl := flanks _ mid (r.L-1) (by omega) (.inl (by omega))
    have fr := flanks _ mid r.R (by omega) (.inr le_rfl)
    have left : (plate j e.y (s+3076*j.s.high) (k-armLen j k true)).age.on+100 < j.s.U →
        (plate j e.y (s+3076*j.s.high) (k-armLen j k true)).age.on ≤
          (plate j e.y (s+3076*j.s.high) (r.L-1)).age.on+62 ∧
        (plate j e.y (s+3076*j.s.high) (r.L-1)).age.on ≤
          (plate j e.y (s+3076*j.s.high) (k-armLen j k true)).age.on+62 := by
      intro safe
      have := row_span (j:=j) (f:=plate j e.y (s+3076*j.s.high)) (show k-armLen j k true ≤ r.L-1 by omega)
        (fun n _ hn => by have := flanks _ mid n (by omega) (.inl (by omega)); omega)
        (fun n _ hn => g.paired _ mid n (by omega) (by omega))
      omega
    have right : (plate j e.y (s+3076*j.s.high) (k+1+armLen j k false)).age.on+100 < j.s.U →
        (plate j e.y (s+3076*j.s.high) (k+1+armLen j k false)).age.on ≤
          (plate j e.y (s+3076*j.s.high) r.R).age.on+62 ∧
        (plate j e.y (s+3076*j.s.high) r.R).age.on ≤
          (plate j e.y (s+3076*j.s.high) (k+1+armLen j k false)).age.on+62 := by
      intro safe
      have := row_span (j:=j) (f:=plate j e.y (s+3076*j.s.high)) (show r.R ≤ k+1+armLen j k false by omega)
        (fun n _ hn => by have := flanks _ mid n (by omega) (.inr (by omega)); omega)
        (fun n _ hn => g.paired _ mid n (by omega) (by omega))
      omega
    have fa := flanks _ mid (k-armLen j k true) (by omega) (.inl (by omega))
    have fb := flanks _ mid (k+1+armLen j k false) (by omega) (.inr (by omega))
    have := left (by omega)
    have := right (by omega)
    omega
  have near : let f := plate j e.y s
      (f k).age.on ≤ (f (k+1)).age.on+100000 ∧ (f (k+1)).age.on ≤ (f k).age.on+100000 := by
    have ml := lip (r.L-1) (by omega) (.inl (by omega))
    have mr := lip r.R (by omega) (.inr le_rfl)
    have sl := g.half first low₀ (m:=r.L-1) (n:=k) (by omega) (by omega) (.inl le_rfl)
    have sr := g.half first low₀ (m:=k+1) (n:=r.R) (by omega) (by omega) (.inr (by omega))
    dsimp only
    omega
  have all := g.stay_low_long size le_rfl c.young near cap
  have duel := g.shore le_rfl size (fun w hw => (all w hw).1) (fun w hw => (all w hw).2) c.quiet
  exact duel.sample.not_ge c.gap

/-- The lone open pair of a held slot. -/
theorem NearHeld.alone (g : e.NearHeld r a u) (q : e.Urgent i v a b)
    (cover : e.nearClear r) (l : 0 < r.L) (h : r.R < j.s.Q) (len : 1 ≤ r.length) (later : v+45490*j.s.high ≤ u)
    (last : j.warmEnd u r ≤ v+60000000*j.s.high) (lo : 21 ≤ k) (hi : k+23 ≤ j.s.Q)
    (cut : ∀ t ∈ Set.Icc (purged j.A u+41*j.s.high) (j.observeAt u r), ¬joint j.A e.y t k)
    (row : ∀ t ∈ Set.Icc (purged j.A u+349*j.s.high) (j.warmEnd u r),
      ∀ m, m+1 < j.s.Q → m ≠ k → joint j.A e.y t m) :
    Alone j e.y k (purged j.A u+349*j.s.high) (j.observeAt u r) := by
  have clip : j.observeAt u r ≤ j.warmEnd u r := by rw [←observe_end]; exact le_self_add
  have open' : purged j.A u+349*j.s.high ≤ j.observeAt u r :=
    le_self_add.trans (near_split (j:=j) (u:=u) len)
  have early : purged j.A u+41*j.s.high ≤ purged j.A u+349*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have low : a ≤ purged j.A u := le_self_add.trans (q.land.near.le.trans
    (q.land.drySide.le.trans (le_self_add.trans (later.trans le_self_add))))
  refine ⟨lo,hi,fun m hm => (g.full m hm).during le_self_add open' clip,
    fun w hw m hm => (g.placed ⟨le_self_add.trans hw.1,hw.2.trans clip⟩ hm).2,
    fun w hw => row w ⟨hw.1,hw.2.trans clip⟩,fun w hw => cut w ⟨early.trans hw.1,hw.2⟩,fun w hw => ?_⟩
  exact q.near_seam_hue cover g.outside l h (by omega)
    ⟨low.trans (le_self_add.trans hw.1),hw.2.trans clip⟩ (last.trans q.room.le) (row w ⟨hw.1,hw.2.trans clip⟩)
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

/-- Input 3b, for openings with two pitches clear at both ends, cut down to clocks. -/
def NearClocks : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → nearTipL e → ¬e.lit v →
      ∀ r' : Rims j.s, e.nearClear r' → 2 ≤ r'.L → r'.R+2 ≤ j.s.Q → ∀ n < 1000, e.NearHeld r' a (slot j v n) →
      ∀ k, 21 ≤ k → k+23 ≤ j.s.Q → r'.L ≤ k+1 → k < r'.R →
      (∀ t ∈ Set.Icc (purged j.A (slot j v n)+349*j.s.high) (j.warmEnd (slot j v n) r'),
        ∀ m, m+1 < j.s.Q → m ≠ k → joint j.A e.y t m) →
      ∃ s, purged j.A (slot j v n)+349*j.s.high ≤ s ∧
        s+3590*j.s.high ≤ j.observeAt (slot j v n) r' ∧
        ((28 < (plate j e.y s (r'.L-1)).age.on ∧ 28 < (plate j e.y s r'.R).age.on) ∨
          ∀ w ∈ Set.Ico s (s+2*j.s.high), ∀ m < j.s.Q, (plate j e.y w m).age.on < j.s.U-1) ∧
        (∀ w ∈ Set.Icc s (s+3590*j.s.high), ∀ d, edgeLen j k d < 127 → quietEnd j e.y d w) ∧
        |axis (plate j e.y (s+3076*j.s.high) (k-armLen j k true))-
          axis (plate j e.y (s+3076*j.s.high) (k+1+armLen j k false))| ≤
            ((armLen j k true+armLen j k false+1:ℕ):ℤ)

/-- Input 3c, the same seam when the opening comes within one pitch of an end. -/
def NearEndSeams : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → nearTipL e → ¬e.lit v →
      ∀ r' : Rims j.s, e.nearClear r' → (r'.L ≤ 1 ∨ j.s.Q ≤ r'.R+1) →
      ∀ n < 1000, e.NearHeld r' a (slot j v n) →
      ∀ k, 21 ≤ k → k+23 ≤ j.s.Q → r'.L ≤ k+1 → k < r'.R →
      (∀ t ∈ Set.Icc (purged j.A (slot j v n)+349*j.s.high) (j.warmEnd (slot j v n) r'),
        ∀ m, m+1 < j.s.Q → m ≠ k → joint j.A e.y t m) →
      ∃ t ∈ Set.Icc (purged j.A (slot j v n)+41*j.s.high) (j.observeAt (slot j v n) r'), joint j.A e.y t k

/-- The seam input from the clock comparison and the seams of openings at an end. -/
theorem near_seams_of (one : NearClocks) (two : NearEndSeams) : NearSeams := by
  intro g j init e req i v a b r rem tip dark r' cover n idx held k lo hi kl kr row
  by_cases edge : r'.L ≤ 1 ∨ j.s.Q ≤ r'.R+1
  · exact two g j init e req rem tip dark r' cover edge n idx held k lo hi kl kr row
  by_contra! cut
  have l : 2 ≤ r'.L := by omega
  have h : r'.R+2 ≤ j.s.Q := by omega
  obtain ⟨s,first,stop,start₀,quiet,gap⟩ := one g j init e req rem tip dark r' cover l h n idx held k lo hi kl kr row
  have q := rem.toUrgent
  have len : 1 ≤ r'.length := by
    by_contra none
    have empty : r'.R ≤ r'.L := by unfold Rims.length at none; omega
    obtain ⟨m,on,hit⟩ := rem.hitSite
    exact cover m on (by omega) hit
  obtain ⟨start,last⟩ := near_dates (j:=j) (r:=r') v idx
  have alone := held.alone q cover (by omega) (by omega) len start last lo hi cut row
  have clip : j.observeAt (slot j v n) r' ≤ j.warmEnd (slot j v n) r' := by
    rw [←observe_end]; exact le_self_add
  have as : a ≤ s := le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
    (le_self_add.trans (start.trans (le_self_add.trans (le_self_add.trans first))))))
  have done := stop.trans (clip.trans last)
  have seen : e.planted r' a (s+3590*j.s.high) :=
    fun n o t y => held.outside n o t ⟨y.1,y.2.trans (stop.trans clip)⟩
  have solo := alone.shorter first stop le_self_add
  refine q.no_near_clock cover l h kl kr solo as done seen ⟨?_,quiet,gap⟩
  rcases start₀ with ⟨left,right⟩|young
  · exact q.near_young_of_lips cover l h kl kr solo as done seen left right
  exact young

/-- The near-end input from held slots, clocks and the seams of openings at an end. -/
theorem near_tip_of_clocks (one : NearHeldSlots) (two : NearClocks) (three : NearEndSeams) : NearTipL :=
  near_tip_of one (near_seams_of two three)

/-- relight's exact statement with the near-end input in three parts. -/
theorem actual_of_near_clocks (one : TracesL) (two : LongClocks) (a : NearHeldSlots) (b : NearClocks)
    (c : NearEndSeams) (four : WideStrike) : actualOn ‹_› :=
  actual_of_long one two (near_tip_of_clocks a b c) four
end
end Gacs.Paper.Frontier.GTargets
#print axioms Gacs.Paper.Frontier.GTargets.near_tip_of_clocks
#print axioms Gacs.Paper.Frontier.GTargets.actual_of_near_clocks
