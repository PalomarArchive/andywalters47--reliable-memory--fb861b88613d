module

public import Mine.NearQuiet
public import Mine.NearLane
public import Gacs.Paper.S17.RidgeAddress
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

/-! UNCOMPILED. Copy of `EndSeamShift.lean` of the stopped helper (folder `GENESIS-relight-claude-early`), read through
by hand on 22 Dec 2026 and unchanged apart from this header. Do not import both. `Gacs/Paper/S17/RidgeAddress.lean` is
not in the joint snapshot and has to be added there (its only import, `RidgeReturn`, is the same file in both).

The seam of an opening that comes within one pitch of an end of the row. No clocks are needed here. Either a
narrower opening, two pitches clear of both ends, has the same surviving exterior, and the seam is one that
`NearClocks` already excludes; or the outer pitch of the pair was refilled while the inner one stood, and then the
refill came from the inner one and the pair has been joined ever since. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15 Chain
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {i k m n : ℕ}
  {v a b s t u w z T : Time} {r r₀ : Rims j.s} {x y : ℤ}

/-- All tests of the row are good from 23 dwells after the last hit. -/
theorem end_watch (hit : e.impact v) (length : v+60000000*j.s.high < e.v)
    (fin : T ≤ v+60000000*j.s.high) : j.watchedRow e.y (v+23*j.s.high) T := by
  have clean := e.healing_area hit length
  have warm : 2*j.A.M.P.upper ≤ v+20*j.s.high :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 20) zero_le) le_add_self
  have start : v+20*j.s.high+3*j.s.high ≤ v+23*j.s.high := by
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have ok : 3*j.A.M.P.upper ≤ v+23*j.s.high := le_add_self.trans start
  intro k on
  refine ⟨ok,?_⟩
  intro y near w back speed
  have prior : v+20*j.s.high < w :=
    lt_of_add_lt_add_right (start.trans_lt back)
  apply clean.testedAt warm _ (prior.trans_le le_self_add) (speed.trans fin)
  have lower : (0:ℤ) ≤ (k:ℤ)*j.M.B := by positivity
  have upper : (k:ℤ)*j.M.B ≤ (j.s.Q:ℤ)*j.M.B :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast on.le) (by positivity)
  rw [add_mul]
  rcases near with rfl | ⟨u,rfl⟩
  · unfold Seventeen.baseAt
    rw [Set.mem_Icc,show j.A.M.B=j.M.B from rfl]
    omega
  unfold Gap15.near Seventeen.baseAt Ten.shift
  rw [Set.mem_Icc,show j.A.M.B=j.M.B from rfl]
  cases u <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega

/-- A refilled member and the neighbour that gave it life stay joined while both live, if the neighbour had stood
for two dwells before. -/
theorem born_contact {dir : Bool} (f : funded j.s) (test : FrontTests j.A x s T)
    (test' : FrontTests j.A (near j.A x dir) s T) (from₀ : s ≤ w) (old : w+2*j.s.high ≤ z)
    (pos : s < z) (born : Restored j.A x dir u z T)
    (mate : ∀ y ∈ Set.Icc w T, member j.A (near j.A x dir) y) : j.contact x dir T := by
  have zT := born.ordered
  have wz : w ≤ z := le_self_add.trans old
  have run : MemberRun j.A x z T := ⟨j.ground,zT,born.held,
    fun y h => test.check (.inl rfl) (pos.le.trans h.1) h.2⟩
  have peer : MemberRun j.A (near j.A x dir) w T := ⟨j.ground,wz.trans zT,mate,
    fun y h => test'.check (.inl rfl) (from₀.trans h.1) h.2⟩
  have meet := (born.parent j.ground (j.protocol f) test pos zT).2
  exact grant_lock f run peer (fresh_run f test pos zT born) (.inl old) le_rfl wz zT meet

/-- Left of the centre strip a pitch is refilled from its right, so the pair k,k+1 is joined. -/
theorem Urgent.born_from_right (q : e.Urgent i v a b) (f : funded j.s) (on : k+1 < j.s.Q)
    (low : (k:ℤ) ≤ center j.s-delta) {dir : Bool} (from₀ : v+23*j.s.high ≤ w) (old : w+2*j.s.high ≤ z)
    (last : T ≤ v+60000000*j.s.high)
    (born : Restored j.A (Seventeen.baseAt j.A e.y k) dir u z T)
    (seat : (plate j e.y T k).addr.val = (k:ℤ))
    (mate : ∀ y ∈ Set.Icc w T, member j.A (Seventeen.baseAt j.A e.y (k+1)) y) : joint j.A e.y T k := by
  have H : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have safe := end_watch q.hit q.room last
  have pos : v+23*j.s.high < z :=
    from₀.trans_lt ((lt_add_of_pos_right _ (by positivity)).trans_le old)
  have test := safe k (by omega)
  have run : MemberRun j.A (Seventeen.baseAt j.A e.y k) z T := ⟨j.ground,born.ordered,born.held,
    fun y h => test.check (.inl rfl) (pos.le.trans h.1) h.2⟩
  have side := exterior_order f born run seat
  have right : dir = true := by
    by_contra no
    have eq : dir = false := by simpa using no
    subst eq
    simp only [Bool.false_eq_true,ite_false] at side
    omega
  subst right
  have eq := forward_site j.A e.y k
  have := born_contact f test (eq ▸ safe (k+1) on) from₀ old pos born (eq ▸ mate)
  unfold contact at this
  rw [eq] at this
  exact this

/-- The mirror statement right of the centre strip. -/
theorem Urgent.born_from_left (q : e.Urgent i v a b) (f : funded j.s) (on : k+1 < j.s.Q)
    (high : center j.s+delta ≤ (k:ℤ)+1) {dir : Bool} (from₀ : v+23*j.s.high ≤ w) (old : w+2*j.s.high ≤ z)
    (last : T ≤ v+60000000*j.s.high)
    (born : Restored j.A (Seventeen.baseAt j.A e.y (k+1)) dir u z T)
    (seat : (plate j e.y T (k+1)).addr.val = ((k+1:ℕ):ℤ))
    (mate : ∀ y ∈ Set.Icc w T, member j.A (Seventeen.baseAt j.A e.y k) y) : joint j.A e.y T k := by
  have H : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have safe := end_watch q.hit q.room last
  have pos : v+23*j.s.high < z :=
    from₀.trans_lt ((lt_add_of_pos_right _ (by positivity)).trans_le old)
  have test := safe (k+1) on
  have run : MemberRun j.A (Seventeen.baseAt j.A e.y (k+1)) z T := ⟨j.ground,born.ordered,born.held,
    fun y h => test.check (.inl rfl) (pos.le.trans h.1) h.2⟩
  have side := exterior_order f born run seat
  have left : dir = false := by
    by_contra no
    have eq : dir = true := by simpa using no
    subst eq
    simp only [ite_true] at side
    push_cast at side
    omega
  subst left
  have eq := prior_site j.A e.y k
  have := born_contact f test (eq ▸ safe k (by omega)) from₀ old pos born (eq ▸ mate)
  unfold contact at this
  rw [eq] at this
  exact Thirteen.swap _ _ _ this

/-- A shorter opening ends its slot no later. -/
theorem slot_shrinks (short : r₀.length ≤ r.length) :
    j.observeAt u r₀ ≤ j.observeAt u r ∧ j.warmEnd u r₀ ≤ j.warmEnd u r := by
  have key : settledAt j.A u r₀+j.serviceTail r₀ ≤ settledAt j.A u r+j.serviceTail r := by
    unfold settledAt rounds serviceTail
    change purged j.A u+(r₀.length:Time)*(2174*j.s.high)+2772*j.s.high+_ ≤
      purged j.A u+(r.length:Time)*(2174*j.s.high)+2772*j.s.high+_
    rcases short.eq_or_lt with eq|less
    · rw [eq]
    have cast : (r₀.length:Time)+1 ≤ (r.length:Time) := by exact_mod_cast less
    have step : (r₀.length:Time)*(2174*j.s.high)+2174*j.s.high ≤ (r.length:Time)*(2174*j.s.high) := by
      calc _ = ((r₀.length:Time)+1)*(2174*j.s.high) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right cast zero_le
    have tail : (if r₀.length ≤ 21 then 179*j.s.high else 0 : Time) ≤ 2174*j.s.high := by
      split_ifs
      · exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
      exact zero_le
    calc _ ≤ purged j.A u+(r₀.length:Time)*(2174*j.s.high)+2772*j.s.high+2174*j.s.high :=
          add_le_add_right tail _
      _ = purged j.A u+((r₀.length:Time)*(2174*j.s.high)+2174*j.s.high)+2772*j.s.high := by ring
      _ ≤ purged j.A u+(r.length:Time)*(2174*j.s.high)+2772*j.s.high :=
          add_le_add_left (add_le_add_right step _) _
      _ ≤ _ := le_self_add
  unfold observeAt warmEnd
  rw [←add_assoc,←add_assoc,←add_assoc,←add_assoc]
  exact ⟨add_le_add_left key _,add_le_add_left key _⟩

/-- A held slot is held around every narrower opening whose exterior survives. -/
theorem NearHeld.narrow (g : e.NearHeld r a u) (short : r₀.length ≤ r.length)
    (out : e.planted r₀ a (j.warmEnd u r₀)) : e.NearHeld r₀ a u := by
  have stop := (slot_shrinks (j:=j) (u:=u) short).2
  have order : purged j.A u ≤ j.warmEnd u r₀ := by
    unfold warmEnd settledAt rounds
    rw [add_assoc,add_assoc]
    exact le_self_add
  refine ⟨out,⟨fun n on c ac ct live w cw wt => g.kept.stays n on c ac (ct.trans stop) live w cw (wt.trans stop),
    fun n on w aw wt live => g.kept.aligned n on w aw (wt.trans stop) live⟩,
    fun n on => (g.full n on).during le_rfl order stop⟩
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.born_from_right
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.born_from_left
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.NearHeld.narrow
