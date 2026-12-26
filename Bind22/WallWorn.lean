module

public import Bind22.WallTorn
public import Anchor22.Fill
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

/-! `brim_worn_sharp'` and `brim_worn_full'` with `settledMid` in place of `dry`, and without the case of an arm. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {r : Rims j.s} {i k m n E P : ℕ}
  {a b c g s t u v w : Time}

/-- A full constant stretch of 4000 dwells between s and t ends with every pair of the row joined. -/
def settledMid (e : j.RecoveryWindow) (r : Rims j.s) (s t : Time) : Prop :=
  ∀ c b, s ≤ c → b ≤ t → c+4000*j.s.high ≤ b → Support.Fixed j e.y r c b →
    (∀ k < j.s.Q, member j.A (Seventeen.baseAt j.A e.y k) c) → ∀ k, k+1 < j.s.Q → joint j.A e.y b k

/-- The first loss after s, once the opening has had time to fill, is that of a worn member. -/
theorem Urgent.brim_worn_torn (q : e.Urgent i v a b) (hP : 2536 ≤ P) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (shape : e.Brim r) (last : w ≤ v+60000000*j.s.high)
    (out : e.heldFlanks r a w) (base : v+51190*j.s.high ≤ s) (few : (e.bare r s).card ≤ E)
    (lk : r.L ≤ k) (kr : k < r.R) (bad : e.falls k s w)
    (least : ∀ n z, r.L ≤ n → n < r.R → e.falls n s z → w ≤ z)
    (dry : e.settledMid r s w) (offc : ¬Control.midway j.s (k:ℤ))
    (long : pace' j P s E+4001*j.s.high ≤ w)
    (swept : j.Swept e.y r s w) (rim : ¬j.RimLate e.y s w) :
    ∃ g c b', e.Worn r s g c b' w k ∧ ∀ z ∈ Set.Icc c g, ∀ k, r.L ≤ k → k < r.R → ¬e.torn k z := by
  obtain ⟨sw,gone,c₀,sc₀,cw₀,old⟩ := bad
  have none (T : Time) (Tw : T < w) (n) (ln : r.L ≤ n) (nr : n < r.R) : ¬fell j e.y n s T := by
    rintro ⟨z,hz,h⟩
    exact absurd (least n z ln nr h) (not_le.mpr (hz.2.trans_lt Tw))
  have rows := span_rows (u:=v+45490*j.s.high) q.hit q.room le_self_add last
  have ps : purged j.A (v+45490*j.s.high) = v+51190*j.s.high := by
    change v+45490*j.s.high+5700*j.s.high = _; ring
  have on : k < j.s.Q := kr.trans_le r.inside
  have safe := rows k on
  rw [ps] at safe
  have sw' : s ≤ w := sc₀.trans cw₀.le
  obtain ⟨b',act,mem⟩ := outgoing cw₀ (safe.check (.inl rfl) (base.trans sw') le_rfl) sw old
  have late : pace' j P s E+2600*j.s.high+1400*j.s.high ≤ b' := by
    have h : pace' j P s E+2600*j.s.high+1400*j.s.high+j.s.high < b'+j.s.high := by
      refine lt_of_le_of_lt (le_trans (le_of_eq ?_) long) act.short
      ring
    exact (lt_of_add_lt_add_right h).le
  let A : Time := pace' j P s E
  have sA : s ≤ A := le_self_add
  have Ab : A ≤ b' := le_self_add.trans (le_self_add.trans late)
  have seen : e.heldFlanks r a b' := fun n o z y => out n o z ⟨y.1,y.2.trans act.before.le⟩
  have lb := act.before.le.trans last
  have whole := q.brim_full_sharp' hP f init big shape lb seen base few Ab (none b' act.before)
    (swept.shorter le_rfl act.before.le) (fun h => rim (h.wider le_rfl act.before.le))
  obtain ⟨D',hD'⟩ := exists_add_of_le (base.trans sA)
  have pu : purged j.A (v+45490*j.s.high+D') = A := by
    rw [hD']; change v+45490*j.s.high+D'+5700*j.s.high = _; ring
  have fixed₀ : Support.Fixed j e.y r A b' := by
    have := q.fixed_by_flanks (u:=v+45490*j.s.high+D') (t:=b') f init big shape le_self_add
      (by rw [pu]; exact Ab) lb seen
      (fun n ln nr hurt => none b' act.before n ln nr (fell_mono (by rw [pu]; exact sA) le_rfl hurt))
      (by
        rw [pu]
        exact fun ⟨n,_,nr,gone',_⟩ => gone' (whole _ ⟨le_rfl,Ab⟩ n (nr.trans_le r.inside)))
      (by rw [pu]; exact swept.shorter sA act.before.le)
    rwa [pu] at this
  have mid := dry A b' sA act.before.le (le_trans (le_of_eq (by
    change pace' j P s E+_ = _; ring)) late) fixed₀ (whole A ⟨le_rfl,Ab⟩)
  -- every pair is joined at the last read, and a member joined on both sides is not lost
  obtain ⟨side,way,cut⟩ := fixed₀.loss_side f on offc mem act gone
  refine (cut ?_).elim
  cases side
  · have one : k ≠ 0 := by rintro rfl; simp [Support.onward] at way
    have meet := joint_back.mp (mid (k-1) (by omega))
    rwa [show k-1+1 = k by omega] at meet
  have next : k+1 < j.s.Q := by simp only [Support.onward,ite_true] at way; omega
  exact joint_contact.mp (mid k next)

/-- The same with the full row before the loss kept. -/
theorem Urgent.brim_worn_clear {M : ℕ} (q : e.Urgent i v a b) (hP : 2536 ≤ P) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (shape : e.Brim r) (last : w ≤ v+60000000*j.s.high)
    (out : e.heldFlanks r a w) (base : v+51190*j.s.high ≤ s) (few : (e.bare r s).card ≤ M)
    (lk : r.L ≤ k) (kr : k < r.R) (bad : e.falls k s w)
    (least : ∀ n z, r.L ≤ n → n < r.R → e.falls n s z → w ≤ z)
    (dry : e.settledMid r s w) (offc : ¬Control.midway j.s (k:ℤ)) (long : pace' j P s M+4001*j.s.high ≤ w)
    (swept : j.Swept e.y r s w) (rim : ¬j.RimLate e.y s w) : e.wornFull r v w := by
  obtain ⟨g',c',b',worn,dryc⟩ := q.brim_worn_torn hP f init big shape last out base few lk kr bad least dry offc long swept rim
  have h₁ : pace' j P s M+4001*j.s.high < c'+1401*j.s.high :=
    calc pace' j P s M+4001*j.s.high ≤ w := long
      _ < b'+j.s.high := worn.short
      _ = c'+1401*j.s.high := by rw [←worn.long]; ring
  have h₂ : pace' j P s M+1401*j.s.high ≤ pace' j P s M+4001*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have pc : pace' j P s M ≤ c' := (lt_of_add_lt_add_right (h₂.trans_lt h₁)).le
  have cb : c' ≤ b' := worn.long ▸ le_self_add
  have bw := worn.read
  have none (n : ℕ) (ln : r.L ≤ n) (nr : n < r.R) : ¬fell j e.y n s b' := by
    rintro ⟨z,hz,h⟩
    exact absurd (least n z ln nr h) (not_le.mpr (hz.2.trans_lt bw))
  have whole := q.brim_full_sharp' hP f init big shape (bw.le.trans last)
    (fun n o z y => out n o z ⟨y.1,y.2.trans bw.le⟩) base few (pc.trans cb) none
    (swept.shorter le_rfl bw.le) (fun h => rim (h.wider le_rfl bw.le))
  have sp : s ≤ pace' j P s M := le_self_add
  have far : s+2000*j.s.high ≤ w :=
    (add_le_add sp (mul_le_mul_of_nonneg_right (by norm_num) zero_le)).trans long
  exact ⟨s,g',c',b',k,⟨base,far,worn,bad,least,dryc⟩,whole c' ⟨pc,cb⟩⟩


end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
