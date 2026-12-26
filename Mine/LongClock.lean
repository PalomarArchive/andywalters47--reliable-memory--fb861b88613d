module

public import Mine.SeamClock
public import Mine.Ladder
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

/-! The seam contradiction from heights read 62 pitches out, beyond every struck pitch. Same proof as
`Mine/SeamClock` with the wide duel. -/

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

/-- Heights 125 apart at most, two pitches 125 apart in the row: ages 125 apart at most. -/
theorem gap_ages_long {f : ℕ → Cell j.s} {l h : ℕ} (far : h = l+125)
    (pl : (f l).addr.val = (l:ℤ)) (ph : (f h).addr.val = (h:ℤ))
    (fit : |axis (f l)-axis (f h)| ≤ 125) :
    (f l).age.on ≤ (f h).age.on+125 ∧ (f h).age.on ≤ (f l).age.on+125 := by
  unfold axis Seventeen.height centerDist at fit
  rw [pl,ph] at fit
  subst far
  rw [abs_le] at fit
  simp only [abs_eq_max_neg] at fit
  push_cast at fit
  omega

/-- The clock facts a seam needs: no pitch on the final tick for two dwells from s, and the heights
62 pitches out within 125 at one reading 3076 dwells later. -/
structure LongClock (j : Stage p d) (x : ℤ) (k : ℕ) (s : Time) : Prop where
  young : ∀ w ∈ Set.Ico s (s+2*j.s.high), ∀ n < j.s.Q, (plate j x w n).age.on < j.s.U-1
  gap : let c := plate j x (s+3076*j.s.high)
    |axis (c (k-62))-axis (c (k+63))| ≤ 125

/-- If both lips of the opening are past tick 28 at s, no pitch is on the final tick for two dwells. -/
theorem Urgent.long_young_of_lips (q : e.Urgent i v a b) (cover : e.contained r)
    (l : 46 ≤ r.L) (h : r.R+46 ≤ j.s.Q) (kl : r.L ≤ k+1) (kr : k < r.R)
    (g : Lone j e.y k s (s+3590*j.s.high)) (as : a ≤ s)
    (last : s+3590*j.s.high ≤ v+60000000*j.s.high) (seen : e.planted r a (s+3590*j.s.high))
    (left : 28 < (plate j e.y s (r.L-1)).age.on) (right : 28 < (plate j e.y s r.R).age.on) :
    ∀ w ∈ Set.Ico s (s+2*j.s.high), ∀ n < j.s.Q, (plate j e.y w n).age.on < j.s.U-1 := by
  have width := r.middle (by omega) (by omega)
  unfold delta at width
  have big := q.core.size
  have flanks (w) (hw : w ∈ Set.Icc s (s+3590*j.s.high)) (n) (on : n < j.s.Q)
      (out : n < r.L ∨ r.R ≤ n) : (plate j e.y w n).age.on+4*j.s.Q < j.s.U :=
    q.long_young cover ⟨on,out⟩ ⟨as.trans hw.1,hw.2.trans (last.trans q.room.le)⟩ (hw.2.trans last)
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

namespace Lone
variable (q : Lone j x k s t)
include q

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

/-- The wide duel from a lone open pair, given the clock conditions. -/
theorem long_duel (len : s+3590*j.s.high ≤ t) (left : 129 ≤ k) (right : k+130 < j.s.Q) (size : 2000000 < j.s.U)
    (low : ∀ w ∈ Set.Icc s t, ∀ n < j.s.Q, (plate j x w n).age.on < j.s.U-1)
    (near : ∀ w ∈ Set.Icc s t, let f := plate j x w
      (f k).age.on ≤ (f (k+1)).age.on+300100 ∧ (f (k+1)).age.on ≤ (f k).age.on+300100) :
    Long j x k s t :=
  ⟨q.duel (le_trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _) len) size low near,
    left,right,len⟩

end Lone

/-- A lone seam cannot meet the clock facts: the library's duel would close it. -/
theorem Urgent.no_long_clock (q : e.Urgent i v a b) (cover : e.contained r)
    (l : 130 ≤ r.L) (h : r.R+130 ≤ j.s.Q) (kl : r.L ≤ k+1) (kr : k < r.R)
    (g : Lone j e.y k s (s+3590*j.s.high)) (as : a ≤ s)
    (last : s+3590*j.s.high ≤ v+60000000*j.s.high) (seen : e.planted r a (s+3590*j.s.high))
    (c : LongClock j e.y k s) : False := by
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
  have far := gap_ages_long (j:=j) (f:=plate j e.y (s+3076*j.s.high)) (l:=k-62) (h:=k+63) (by omega)
    (g.pos _ mid _ (by omega)) (g.pos _ mid _ (by omega)) c.gap
  have near₀ : (plate j e.y (s+3076*j.s.high) (r.L-1)).age.on ≤
      (plate j e.y (s+3076*j.s.high) r.R).age.on+300 ∧
      (plate j e.y (s+3076*j.s.high) r.R).age.on ≤
      (plate j e.y (s+3076*j.s.high) (r.L-1)).age.on+300 := by
    have fl := flanks _ mid (r.L-1) (by omega) (.inl (by omega))
    have fr := flanks _ mid r.R (by omega) (.inr le_rfl)
    have left : (plate j e.y (s+3076*j.s.high) (k-62)).age.on+100 < j.s.U →
        (plate j e.y (s+3076*j.s.high) (k-62)).age.on ≤
          (plate j e.y (s+3076*j.s.high) (r.L-1)).age.on+62 ∧
        (plate j e.y (s+3076*j.s.high) (r.L-1)).age.on ≤
          (plate j e.y (s+3076*j.s.high) (k-62)).age.on+62 := by
      intro safe
      have := row_span (j:=j) (f:=plate j e.y (s+3076*j.s.high)) (show k-62 ≤ r.L-1 by omega)
        (fun n _ hn => by have := flanks _ mid n (by omega) (.inl (by omega)); omega)
        (fun n _ hn => g.paired _ mid n (by omega) (by omega))
      omega
    have right : (plate j e.y (s+3076*j.s.high) (k+63)).age.on+100 < j.s.U →
        (plate j e.y (s+3076*j.s.high) (k+63)).age.on ≤
          (plate j e.y (s+3076*j.s.high) r.R).age.on+62 ∧
        (plate j e.y (s+3076*j.s.high) r.R).age.on ≤
          (plate j e.y (s+3076*j.s.high) (k+63)).age.on+62 := by
      intro safe
      have := row_span (j:=j) (f:=plate j e.y (s+3076*j.s.high)) (show r.R ≤ k+63 by omega)
        (fun n _ hn => by have := flanks _ mid n (by omega) (.inr (by omega)); omega)
        (fun n _ hn => g.paired _ mid n (by omega) (by omega))
      omega
    have fa := flanks _ mid (k-62) (by omega) (.inl (by omega))
    have fb := flanks _ mid (k+63) (by omega) (.inr (by omega))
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
  have duel := g.long_duel le_rfl (by omega) (by omega) size (fun w hw => (all w hw).1) (fun w hw => (all w hw).2)
  exact duel.sample.not_ge c.gap
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.no_long_clock
