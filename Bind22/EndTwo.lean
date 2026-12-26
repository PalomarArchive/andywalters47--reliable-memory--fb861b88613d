module

public import Bind22.Worn
public import Bind22.FlankHeld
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

/-! At most two pitches of a full row are open at once in an opening that reaches an end. A member open towards the end
has 21 pitches on its other side, and in a full row the neighbour across the open link is open as well. So the open
members on one side lie in 21 pitches, where only one can be open for long. Hence at most two worn losses in 1,549,000
dwells, not four, as long as the row was full before the first. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.Support
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {r : Rims j.s} {a b c g i t u v w z : Time}
  {k l m n : ℕ} {side dir : Bool}

/-- Members open on one side in a full row at an end lie at most 21 pitches apart. -/
theorem Fixed.brim_near (h : Fixed j x r a b) (f : funded j.s) (edge : r.L = 0 ∨ r.R = j.s.Q)
    (full : ∀ n < j.s.Q, ∀ z ∈ Set.Icc a b, member j.A (Seventeen.baseAt j.A x n) z)
    (long : a+390*j.s.high ≤ c) (cb : c ≤ b) (lk : r.L ≤ k) (lr : l < r.R)
    (offk : onward j.s k side) (offl : onward j.s l side)
    (one : ∀ w ∈ Set.Icc (a+41*j.s.high) c, ¬j.contact (Seventeen.baseAt j.A x k) side w)
    (two : ∀ w ∈ Set.Icc (a+41*j.s.high) c, ¬j.contact (Seventeen.baseAt j.A x l) side w)
    (kr : k < r.R) : l ≤ k+21 := by
  have wide := r.ends
  unfold delta at wide
  have ins := r.inside
  have run (n) (on : n < j.s.Q) : MemberRun j.A (Seventeen.baseAt j.A x n) a b :=
    h.run on ⟨h.order,le_rfl⟩ (full n on b ⟨h.order,le_rfl⟩)
  cases side
  · simp only [onward,Bool.false_eq_true,ite_false] at offk offl
    rcases edge with left|right
    · obtain ⟨n,rfl⟩ : ∃ n, k = n+1 := ⟨k-1,by omega⟩
      have room := h.open_room_w (k:=n) (side:=true) f (by omega) (by simp only [onward,ite_true]; omega)
        (run n (by omega)) (fun w hw meet => one w hw (by
          have back := opposite_contact.mpr meet
          rwa [forward_site] at back)) long cb
      have := room.2.2
      simp at this
      omega
    have room := h.open_room_w (k:=l) (side:=false) f (by omega) (by simpa [onward] using offl)
      (run l (by omega)) two long cb
    have := room.2.2
    simp at this
    omega
  simp only [onward,ite_true] at offk offl
  rcases edge with left|right
  · have room := h.open_room_w (k:=k) (side:=true) f (by omega) (by simpa [onward] using offk)
      (run k (by omega)) one long cb
    have := room.2.2
    simp at this
    omega
  have room := h.open_room_w (k:=l+1) (side:=false) f (by omega) (by simp [onward])
    (run (l+1) (by omega)) (fun w hw meet => two w hw (by
      have back := opposite_contact.mpr meet
      rwa [prior_site] at back)) long cb
  have := room.2.2
  simp at this
  omega

/-- Three pitches of the opening cannot all have been read open near the end of one constant stretch of a full row. -/
theorem Fixed.brim_no_three (h : Fixed j x r c t) (f : funded j.s)
    (edge : r.L = 0 ∨ r.R = j.s.Q)
    (full : ∀ n < j.s.Q, ∀ z ∈ Set.Icc c t, member j.A (Seventeen.baseAt j.A x n) z)
    (long : c+392*j.s.high ≤ t) (P : Fin 3 → ℕ) (inj : Function.Injective P) (lo : ∀ n, r.L ≤ P n)
    (hi : ∀ n, P n < r.R) (ex : ∀ n, ∃ i, i < t ∧ t < i+2*j.s.high ∧
      anyExposed (readAt j.fields (Seventeen.baseAt j.A x (P n)) i)) : False := by
  have big {s t : Time} (st : s ≤ t) : c+s*j.s.high ≤ c+t*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right st zero_le) _
  have ins (n) : P n < j.s.Q := (hi n).trans_le r.inside
  have run (n) : MemberRun j.A (Seventeen.baseAt j.A x (P n)) c t :=
    h.run (ins n) ⟨h.order,le_rfl⟩ (full _ (ins n) t ⟨h.order,le_rfl⟩)
  have way (n) : ∃ side, onward j.s (P n) side ∧ ∀ v ∈ Set.Icc (c+41*j.s.high) (c+390*j.s.high),
      ¬j.contact (Seventeen.baseAt j.A x (P n)) side v := by
    obtain ⟨i,it,ti,open'⟩ := ex n
    have late : c+390*j.s.high ≤ i := by
      refine (lt_of_add_lt_add_right (a:=2*j.s.high) ?_).le
      rw [add_assoc,←add_mul]
      exact (le_of_eq (by norm_num)).trans_lt (long.trans_lt ti)
    obtain ⟨side,off,cut⟩ := h.brim_side f (ins n) (run n) ⟨le_self_add.trans late,it.le⟩ open'
    exact ⟨side,off,fun v hv => cut v ⟨hv.1,hv.2.trans late⟩⟩
  choose S off cut using way
  have cb : c+390*j.s.high ≤ t := (big (by norm_num)).trans long
  have pair (m n : Fin 3) (lt : P m < P n) (same : S m = S n) : False := by
    have offn : onward j.s (P n) (S m) := same ▸ off n
    have cutn : ∀ v ∈ Set.Icc (c+41*j.s.high) (c+390*j.s.high),
        ¬j.contact (Seventeen.baseAt j.A x (P n)) (S m) v := by rw [same]; exact cut n
    have near₀ := h.brim_near f edge full le_rfl cb (lo m) (hi n) (off m) offn (cut m) cutn (hi m)
    have shrink {v : Time} (hv : v ∈ Set.Icc (c+41*j.s.high) (c+349*j.s.high)) :
        v ∈ Set.Icc (c+41*j.s.high) (c+390*j.s.high) := ⟨hv.1,hv.2.trans (big (by norm_num))⟩
    exact h.brim_one_open lt (ins n) near₀ ((big (by norm_num)).trans long) (off m) offn (run m) (run n)
      (fun v hv => cut m v (shrink hv)) (fun v hv => cutn v (shrink hv))
  obtain ⟨m,n,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt S (by simp)
  rcases lt_trichotomy (P m) (P n) with lt|eq|gt
  · exact pair m n lt same
  · exact ne (inj eq)
  exact pair n m gt same.symm
end
end Gacs.Paper.Frontier.Stage.Support

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15 Support
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {r : Rims j.s} {i : ℕ} {a b t u v : Time}

/-- Three worn losses, one after another, are impossible within 1,549,000 dwells when the row was full before the first. -/
theorem Urgent.brim_no_three_worn (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (clear : e.nearClear r) (edge : r.L = 0 ∨ r.R = j.s.Q) {S P : Fin 3 → _} {G C B W : Fin 3 → Time}
    (worn : ∀ n, e.Worn r (S n) (G n) (C n) (B n) (W n) (P n))
    (order : ∀ n n', n < n' → W n ≤ C n') (start : v+51190*j.s.high ≤ C 0)
    (last : ∀ n, W n ≤ t) (budget : t ≤ v+60000000*j.s.high)
    (span : t ≤ C 0+((1549000:ℕ):Time)*j.s.high) (out : e.heldFlanks r a t)
    (dry : ∀ z ∈ Set.Icc (C 0) (G 0), ∀ k, r.L ≤ k → k < r.R → ¬e.torn k z)
    (full : ∀ k < j.s.Q, member j.A (Seventeen.baseAt j.A e.y k) (C 0)) : False := by
  have GB (n) : G n ≤ B n := by rw [←(worn n).mark]; exact le_self_add
  have BW (n) : B n ≤ W n := (worn n).read.le
  have CG (n) : C n+1134*j.s.high = G n := by
    have h : C n+1134*j.s.high+266*j.s.high = G n+266*j.s.high := by
      rw [(worn n).mark,←(worn n).long]; ring
    exact add_right_cancel h
  have CW (n) : C n ≤ W n := (le_self_add.trans (CG n).le).trans ((GB n).trans (BW n))
  have GT (n) : G n ≤ t := (GB n).trans ((BW n).trans (last n))
  have rows := span_rows (u:=v+45490*j.s.high) q.hit q.room le_self_add budget
  have ps : purged j.A (v+45490*j.s.high) = v+51190*j.s.high := by
    change v+45490*j.s.high+5700*j.s.high = _; ring
  rw [ps] at rows
  have after (n) : C 0 ≤ C n := by
    rcases eq_or_ne n 0 with rfl|ne
    · exact le_rfl
    exact (CW 0).trans (order 0 n (Fin.pos_of_ne_zero ne))
  have tops (n) : G 0 ≤ G n := by rw [←CG 0,←CG n]; exact add_le_add_left (after n) _
  have near₀ (n) : G n ≤ C 0+((1549000:ℕ):Time)*j.s.high := (GT n).trans span
  have run (n) : MemberRun j.A (Seventeen.baseAt j.A e.y (P n)) (C 0) (G n) := by
    have on : P n < j.s.Q := (worn n).hi.trans_le r.inside
    refine spent_resident f ((rows _ on).narrow start (GT n))
      (q.band_young f init big (worn n).hi start ((GT n).trans budget))
      ((after n).trans (le_self_add.trans (CG n).le)) (near₀ n) ?_ (worn n).spent
    have on' := (worn n).fixed
    refine (on'.run on ⟨on'.order,le_rfl⟩ (worn n).live).live _ ⟨le_self_add.trans (CG n).le,GB n⟩
  have differ (n n' : Fin 3) (h : n < n') : P n ≠ P n' := by
    intro eq
    refine (worn n).gone ?_
    rw [eq]
    exact (run n').live _ ⟨(after n).trans (CW n),(order n n' h).trans (le_self_add.trans (CG n').le)⟩
  have inj : Function.Injective P := by
    intro n n' eq
    by_contra ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact differ n n' h eq
    exact differ n' n h eq.symm
  have big {s t : Time} (st : s ≤ t) : C 0+s*j.s.high ≤ C 0+t*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right st zero_le) _
  have first := (worn 0).fixed.cut le_rfl (le_self_add.trans (CG 0).le) (GB 0)
  have mid : C 0+524*j.s.high ≤ G 0 := (big (by norm_num)).trans (CG 0).le
  have ac : a ≤ C 0 := le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
    (le_self_add.trans start)))
  have dry₀ : ∀ n < j.s.Q, ∀ z ∈ Set.Icc (C 0) (G 0), member j.A (Seventeen.baseAt j.A e.y n) z →
      (∃ side, onward j.s n side ∧ ¬j.contact (Seventeen.baseAt j.A e.y n) side z) →
      ¬((j.fields.repair (j.h (Seventeen.baseAt j.A e.y n) z)).doomed = true ∧
        j.s.U-2*j.s.Q < (j.fields.repair (j.h (Seventeen.baseAt j.A e.y n) z)).age.val) := by
    intro n on z hz live gap old
    have top := hz.2.trans (GT 0)
    by_cases band : r.L ≤ n ∧ n < r.R
    · exact dry z hz n band.1 band.2 ⟨⟨live,old⟩,gap⟩
    exact q.flank_calm clear out budget ⟨on,by omega⟩ (((q.land.drySide.le.trans
      (le_self_add.trans start))).trans hz.1) top old
  refine (first.cut le_rfl le_self_add mid).brim_no_three f edge (fun n on z hz => ?_)
    (big (by norm_num)) P inj (fun n => (worn n).lo) (fun n => (worn n).hi) (fun n => ?_)
  · exact (first.run on ⟨le_rfl,first.order⟩ (full n on)).live z ⟨hz.1,hz.2.trans mid⟩
  refine first.brim_exposed_late_w f ((worn n).hi.trans_le r.inside)
    ((run n).until (le_self_add.trans (CG 0).le) (tops n)) dry₀ (fun z hz => ?_) (big (by norm_num)) ?_
  · obtain ⟨i,_,lt,gt,open'⟩ := spent_open (run n) (near₀ n) (worn n).spent
      ((big (by norm_num)).trans hz.1) (hz.2.trans (tops n))
    exact ⟨i,lt,gt,open'⟩
  rw [add_assoc,←add_mul]
  exact (big (by norm_num)).trans (CG 0).le

/-- A worn date with a full row before it. -/
def wornFull (e : j.RecoveryWindow) (r : Rims j.s) (v o : Time) : Prop := ∃ s g c b k, e.WornAt_w r v s g c b o k ∧
  ∀ n < j.s.Q, member j.A (Seventeen.baseAt j.A e.y n) c

/-- At most two such dates in 1,525,300 dwells. -/
theorem Urgent.worn_two (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (clear : e.nearClear r) (edge : r.L = 0 ∨ r.R = j.s.Q) (out : e.heldFlanks r a t)
    (budget : t ≤ v+60000000*j.s.high)
    {S : Finset Time} (all : ∀ o ∈ S, e.wornFull r v o ∧ u < o ∧ o ≤ u+1525300*j.s.high ∧ o ≤ t) : S.card ≤ 2 := by
  by_contra! many
  obtain ⟨S',sub,three⟩ := Finset.exists_subset_card_eq (show 3 ≤ S.card by omega)
  let O := S'.orderEmbOfFin three
  have mem (n : Fin 3) : O n ∈ S := sub (Finset.orderEmbOfFin_mem S' three n)
  have data (n : Fin 3) := (all _ (mem n)).1
  choose s g c b k h full using data
  have low : u ≤ c 0+1401*j.s.high := (all _ (mem 0)).2.1.le.trans (h 0).near
  have order (n n' : Fin 3) (lt : n < n') : O n ≤ c n' := (h n).order (h n') (O.strictMono lt)
  have last (n : Fin 3) : O n ≤ O 2 := O.monotone (Fin.le_last n)
  refine q.brim_no_three_worn f init big clear edge (t:=O 2) (fun n => (h n).worn) order
    ((h 0).base.trans (h 0).worn.after) last ((all _ (mem 2)).2.2.2.trans budget) ?_
    (fun k o z y => out k o z ⟨y.1,y.2.trans (all _ (mem 2)).2.2.2⟩) (h 0).dry (full 0)
  refine (all _ (mem 2)).2.2.1.trans ((add_le_add_left low _).trans ?_)
  rw [add_assoc,←add_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
