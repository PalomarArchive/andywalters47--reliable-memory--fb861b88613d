module

public import Mine.SeamYoung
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

/-! relight's exact statement with the seam input cut down to one clock comparison. On a calm, full slot
with one open pair k, the row is lit unless the heights 20 pitches out on each side of the seam differ by
more than 41. The input that is left asks for exactly that comparison at one instant, and that no pitch
sits on the final tick for two dwells. Nothing is asked about bills, marks, births or pins. -/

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

/-- Heights 41 apart at most, two pitches 41 apart in the row: ages 41 apart at most. -/
theorem gap_ages {f : ℕ → Cell j.s} {l h : ℕ} (far : h = l+41)
    (pl : (f l).addr.val = (l:ℤ)) (ph : (f h).addr.val = (h:ℤ))
    (fit : |axis (f l)-axis (f h)| ≤ 41) :
    (f l).age.on ≤ (f h).age.on+41 ∧ (f h).age.on ≤ (f l).age.on+41 := by
  unfold axis Seventeen.height centerDist at fit
  rw [pl,ph] at fit
  subst far
  rw [abs_le] at fit
  simp only [abs_eq_max_neg] at fit
  push_cast at fit
  omega

/-- The clock facts a seam needs: no pitch on the final tick for two dwells from s, and the heights
20 pitches out within 41 at one reading 2773 dwells later. -/
structure SeamClock (j : Stage p d) (x : ℤ) (k : ℕ) (s : Time) : Prop where
  young : ∀ w ∈ Set.Ico s (s+2*j.s.high), ∀ n < j.s.Q, (plate j x w n).age.on < j.s.U-1
  gap : let c := plate j x (s+2773*j.s.high)
    |axis (c (k-20))-axis (c (k+21))| ≤ 41

/-- If both lips of the opening are past tick 28 at s, no pitch is on the final tick for two dwells. -/
theorem Urgent.young_of_lips (q : e.Urgent i v a b) (cover : e.contained r)
    (l : 46 ≤ r.L) (h : r.R+46 ≤ j.s.Q) (kl : r.L ≤ k+1) (kr : k < r.R)
    (g : Lone j e.y k s (s+3119*j.s.high)) (as : a ≤ s)
    (last : s+3119*j.s.high ≤ v+60000000*j.s.high) (seen : e.planted r a (s+3119*j.s.high))
    (left : 28 < (plate j e.y s (r.L-1)).age.on) (right : 28 < (plate j e.y s r.R).age.on) :
    ∀ w ∈ Set.Ico s (s+2*j.s.high), ∀ n < j.s.Q, (plate j e.y w n).age.on < j.s.U-1 := by
  have width := r.middle (by omega) (by omega)
  unfold delta at width
  have big := q.core.size
  have flanks (w) (hw : w ∈ Set.Icc s (s+3119*j.s.high)) (n) (on : n < j.s.Q)
      (out : n < r.L ∨ r.R ≤ n) : (plate j e.y w n).age.on+4*j.s.Q < j.s.U :=
    q.long_young cover ⟨on,out⟩ ⟨as.trans hw.1,hw.2.trans (last.trans q.room.le)⟩ (hw.2.trans last)
      (fun n o z y => seen n o z ⟨y.1,y.2.trans hw.2⟩)
  intro w hw
  have more : s+2*j.s.high ≤ s+3119*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have date : w ∈ Set.Icc s (s+3119*j.s.high) := ⟨hw.1,hw.2.le.trans more⟩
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

/-- The bound of `SeamLocal.close` (96) follows from one height comparison at the same date, when no
pitch is on the final tick. No marker rule. -/
theorem Lone.close (g : Lone j x k s t) (hw : w ∈ Set.Icc s t)
    (low : ∀ n < j.s.Q, (plate j x w n).age.on < j.s.U-1)
    (gap : |axis (plate j x w (k-20))-axis (plate j x w (k+21))| ≤ 41) :
    (plate j x w k).age.on ≤ (plate j x w (k+1)).age.on+96 ∧
    (plate j x w (k+1)).age.on ≤ (plate j x w k).age.on+96 := by
  have L := g.L
  have R := g.R
  have far := gap_ages (j:=j) (f:=plate j x w) (l:=k-20) (h:=k+21) (by omega)
    (g.pos _ hw _ (by omega)) (g.pos _ hw _ (by omega)) gap
  have a₀ := g.half hw low (m:=k-20) (n:=k) (by omega) (by omega) (.inl le_rfl)
  have a₁ := g.half hw low (m:=k+1) (n:=k+21) (by omega) (by omega) (.inr (by omega))
  omega

/-- A lone seam cannot meet the clock facts: the library's duel would close it. -/
theorem Urgent.no_clock (q : e.Urgent i v a b) (cover : e.contained r)
    (l : 46 ≤ r.L) (h : r.R+46 ≤ j.s.Q) (kl : r.L ≤ k+1) (kr : k < r.R)
    (g : Lone j e.y k s (s+3119*j.s.high)) (as : a ≤ s)
    (last : s+3119*j.s.high ≤ v+60000000*j.s.high) (seen : e.planted r a (s+3119*j.s.high))
    (c : SeamClock j e.y k s) : False := by
  have width := r.middle (by omega) (by omega)
  unfold delta at width
  have big := q.core.size
  have size : 2000000 < j.s.U := by
    have := q.initial_age (t:=b) ⟨le_self_add.trans q.land.near.le,le_rfl⟩ (k:=0) (by omega)
    omega
  have flanks (w) (hw : w ∈ Set.Icc s (s+3119*j.s.high)) (n) (on : n < j.s.Q)
      (out : n < r.L ∨ r.R ≤ n) : (plate j e.y w n).age.on+4*j.s.Q < j.s.U :=
    q.long_young cover ⟨on,out⟩ ⟨as.trans hw.1,hw.2.trans (last.trans q.room.le)⟩ (hw.2.trans last)
      (fun n o z y => seen n o z ⟨y.1,y.2.trans hw.2⟩)
  have cap (w) (hw : w ∈ Set.Icc s (s+3119*j.s.high)) (n) (on : n < j.s.Q)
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
  have order : s ≤ s+3119*j.s.high := le_self_add
  have first : s ∈ Set.Icc s (s+3119*j.s.high) := ⟨le_rfl,order⟩
  have mid : s+2773*j.s.high ∈ Set.Icc s (s+3119*j.s.high) :=
    ⟨le_self_add,add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _⟩
  have low₀ := c.young s ⟨le_rfl,lt_add_of_pos_right _ (by positivity)⟩
  -- the two lips move little, and are close at the reading
  have lip (n) (on : n < j.s.Q) (out : n < r.L ∨ r.R ≤ n) :
      (plate j e.y s n).age.on ≤ (plate j e.y (s+2773*j.s.high) n).age.on+(2*2773+2) ∧
      (plate j e.y (s+2773*j.s.high) n).age.on ≤ (plate j e.y s n).age.on+(2*2773+2) :=
    drift_short (N:=2773) ((g.life n on).until mid.1 mid.2)
      (fun w hw => by
        have : (plate j e.y w n).age.on+4*j.s.Q < j.s.U :=
          flanks w ⟨hw.1,hw.2.trans mid.2⟩ n on out
        change (plate j e.y w n).age.on < _
        omega) (by norm_num)
  have far := gap_ages (j:=j) (f:=plate j e.y (s+2773*j.s.high)) (l:=k-20) (h:=k+21) (by omega)
    (g.pos _ mid _ (by omega)) (g.pos _ mid _ (by omega)) c.gap
  -- one step between neighbours at the reading, apart from the seam, unless the clock wraps
  have link (n) (on : n+1 < j.s.Q) (ne : n ≠ k) :=
    sibling_offset (g.paired _ mid n on ne)
  have near₀ : (plate j e.y (s+2773*j.s.high) (r.L-1)).age.on ≤
      (plate j e.y (s+2773*j.s.high) r.R).age.on+200 ∧
      (plate j e.y (s+2773*j.s.high) r.R).age.on ≤
      (plate j e.y (s+2773*j.s.high) (r.L-1)).age.on+200 := by
    have fl := flanks _ mid (r.L-1) (by omega) (.inl (by omega))
    have fr := flanks _ mid r.R (by omega) (.inr le_rfl)
    have left : (plate j e.y (s+2773*j.s.high) (k-20)).age.on+100 < j.s.U →
        (plate j e.y (s+2773*j.s.high) (k-20)).age.on ≤
          (plate j e.y (s+2773*j.s.high) (r.L-1)).age.on+20 ∧
        (plate j e.y (s+2773*j.s.high) (r.L-1)).age.on ≤
          (plate j e.y (s+2773*j.s.high) (k-20)).age.on+20 := by
      intro safe
      by_cases c : k-20 ≤ r.L-1
      · have := row_span (j:=j) (f:=plate j e.y (s+2773*j.s.high)) c
          (fun n _ hn => by have := flanks _ mid n (by omega) (.inl (by omega)); omega)
          (fun n _ hn => g.paired _ mid n (by omega) (by omega))
        omega
      have one : k-20 = r.L-1+1 := by omega
      have fl' : (plate j e.y (s+2773*j.s.high) (r.L-1)).age.on < j.s.U-1 := by omega
      have fk : (plate j e.y (s+2773*j.s.high) (r.L-1+1)).age.on < j.s.U-1 := by rw [←one]; omega
      have := age_span (s:=j.s) (link (r.L-1) (by omega) (by omega)) fl' fk
      change (plate j e.y _ (r.L-1+1)).age.on ≤ (plate j e.y _ (r.L-1)).age.on+1 ∧
        (plate j e.y _ (r.L-1)).age.on ≤ (plate j e.y _ (r.L-1+1)).age.on+1 at this
      rw [←one] at this
      omega
    have right : (plate j e.y (s+2773*j.s.high) (k+21)).age.on+100 < j.s.U →
        (plate j e.y (s+2773*j.s.high) (k+21)).age.on ≤
          (plate j e.y (s+2773*j.s.high) r.R).age.on+20 ∧
        (plate j e.y (s+2773*j.s.high) r.R).age.on ≤
          (plate j e.y (s+2773*j.s.high) (k+21)).age.on+20 := by
      intro safe
      by_cases c : r.R ≤ k+21
      · have := row_span (j:=j) (f:=plate j e.y (s+2773*j.s.high)) c
          (fun n _ hn => by have := flanks _ mid n (by omega) (.inr (by omega)); omega)
          (fun n _ hn => g.paired _ mid n (by omega) (by omega))
        omega
      have one : r.R = k+21+1 := by omega
      have fr' : (plate j e.y (s+2773*j.s.high) (k+21+1)).age.on < j.s.U-1 := by rw [←one]; omega
      have fk : (plate j e.y (s+2773*j.s.high) (k+21)).age.on < j.s.U-1 := by omega
      have := age_span (s:=j.s) (link (k+21) (by omega) (by omega)) fk fr'
      change (plate j e.y _ (k+21+1)).age.on ≤ (plate j e.y _ (k+21)).age.on+1 ∧
        (plate j e.y _ (k+21)).age.on ≤ (plate j e.y _ (k+21+1)).age.on+1 at this
      rw [←one] at this
      omega
    by_cases c : k-20 < r.L
    · have fa := flanks _ mid (k-20) (by omega) (.inl c)
      have := left (by omega)
      have := right (by omega)
      omega
    have fb := flanks _ mid (k+21) (by omega) (.inr (by omega))
    have := right (by omega)
    have := left (by omega)
    omega
  have near : let f := plate j e.y s
      (f k).age.on ≤ (f (k+1)).age.on+100000 ∧ (f (k+1)).age.on ≤ (f k).age.on+100000 := by
    have ml := lip (r.L-1) (by omega) (.inl (by omega))
    have mr := lip r.R (by omega) (.inr le_rfl)
    have sl := g.half first low₀ (m:=r.L-1) (n:=k) (by omega) (by omega) (.inl le_rfl)
    have sr := g.half first low₀ (m:=k+1) (n:=r.R) (by omega) (by omega) (.inr (by omega))
    dsimp only
    omega
  have all := g.stay_low size le_rfl c.young near cap
  have duel := g.duel le_rfl size (fun w hw => (all w hw).1) (fun w hw => (all w hw).2)
  exact duel.sample.not_ge c.gap
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.no_clock
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.young_of_lips
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Lone.close
