module

public import Mine.EndFill
public import Mine.EndStub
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

/-! The first late loss in an opening that reaches an end. The row is full and tied beforehand (`EndFill`), so by
`Fixed.end_loss` the lost cell had either waited out its settled wait, exactly as away from the ends, or it stands in
the last 21 pitches and our end cell was linked to a cell of its own arm beyond the end. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {r : Rims j.s} {i k m n E : ℕ}
  {a b c g s t u v w : Time}

/-- Pitch k is one of the last 21 at an end whose end cell is linked outward at some date from s to w. -/
def armed (e : j.RecoveryWindow) (s w : Time) (k : ℕ) : Prop :=
  (k ≤ 20 ∧ ∃ t ∈ Set.Icc s w, j.contact (Seventeen.baseAt j.A e.y 0) false t) ∨
    (j.s.Q ≤ k+21 ∧ ∃ t ∈ Set.Icc s w, j.contact (Seventeen.baseAt j.A e.y (j.s.Q-1)) true t)

/-- The first loss after s, once the opening has had time to fill. -/
theorem Urgent.brim_worn_from (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (shape : e.Brim r) (last : w ≤ v+60000000*j.s.high)
    (out : e.planted r a w) (base : v+51190*j.s.high ≤ s) (few : (e.bare r s).card ≤ E)
    (lk : r.L ≤ k) (kr : k < r.R) (bad : e.falls k s w)
    (least : ∀ n z, r.L ≤ n → n < r.R → e.falls n s z → w ≤ z)
    (dry : e.settledDry r s w)
    (long : pace j s (E+1)+4001*j.s.high ≤ w)
    (swept : j.Swept e.y r s w) (rim : ¬j.RimLate e.y s w) :
    (∃ g c b', e.Worn r s g c b' w k ∧ ∀ z ∈ Set.Icc c g, ∀ k, r.L ≤ k → k < r.R → ¬e.forged k z) ∨
      e.armed s w k := by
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
  have late : pace j s (E+1)+2600*j.s.high+1400*j.s.high ≤ b' := by
    have h : pace j s (E+1)+2600*j.s.high+1400*j.s.high+j.s.high < b'+j.s.high := by
      refine lt_of_le_of_lt (le_trans (le_of_eq ?_) long) act.short
      ring
    exact (lt_of_add_lt_add_right h).le
  obtain ⟨D,hD⟩ := exists_add_of_le late
  let C : Time := pace j s (E+1)+2600*j.s.high+D
  have cb : C+1400*j.s.high = b' := by rw [hD]; change pace j s (E+1)+2600*j.s.high+D+_ = _; ring
  have pc : pace j s (E+1) ≤ C := le_self_add.trans le_self_add
  have sc : s ≤ C := le_self_add.trans pc
  have cbl : C ≤ b' := cb ▸ le_self_add
  have seen : e.planted r a b' := fun n o z y => out n o z ⟨y.1,y.2.trans act.before.le⟩
  have lb := act.before.le.trans last
  have whole := q.brim_full_from f init big shape lb seen base few (pc.trans cbl) (none b' act.before)
    (swept.shorter le_rfl act.before.le) (fun h => rim (h.wider le_rfl act.before.le))
  let A : Time := pace j s (E+1)
  have sA : s ≤ A := le_self_add
  have Ab : A ≤ b' := pc.trans cbl
  obtain ⟨D',hD'⟩ := exists_add_of_le (base.trans sA)
  have pu : purged j.A (v+45490*j.s.high+D') = A := by
    rw [hD']; change v+45490*j.s.high+D'+5700*j.s.high = _; ring
  have fixed₀ : Support.Fixed j e.y r A b' := by
    have := q.brim_fixed (u:=v+45490*j.s.high+D') (t:=b') f init big shape le_self_add
      (by rw [pu]; exact Ab) lb seen
      (fun n ln nr hurt => none b' act.before n ln nr (fell_mono (by rw [pu]; exact sA) le_rfl hurt))
      (by
        rw [pu]
        exact fun ⟨n,_,nr,gone',_⟩ => gone' (whole _ ⟨le_rfl,Ab⟩ n (nr.trans_le r.inside)))
      (by rw [pu]; exact swept.shorter sA act.before.le)
    rwa [pu] at this
  have clean := dry A b' sA act.before.le (le_trans (le_of_eq (by
    change pace j s (E+1)+_ = _; ring)) late) fixed₀ (whole A ⟨le_rfl,Ab⟩)
  have warm : A+390*j.s.high ≤ C :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans le_self_add
  have fixed : Support.Fixed j e.y r C b' := fixed₀.cut pc cbl le_rfl
  let z : Time := C+1133*j.s.high
  have zb : z+267*j.s.high = b' := by
    rw [←cb]; change C+1133*j.s.high+267*j.s.high = _; ring
  have g₀ : z+j.s.high+266*j.s.high = b' := by rw [←zb]; ring
  have cause := fixed.end_loss f on
    (fun t ht fray bad => clean t ⟨warm.trans ht.1,ht.2⟩ k lk kr
      ⟨fixed.run on ⟨cbl,le_rfl⟩ mem |>.live t ht,bad,fray⟩) (u:=z)
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _) zb mem act gone
  have wide {t : Time} (ht : t ∈ Set.Icc C b') : t ∈ Set.Icc s w := ⟨sc.trans ht.1,ht.2.trans act.before.le⟩
  rcases cause with spent|⟨tip,t,ht,meet⟩|⟨tip,t,ht,meet⟩
  rotate_left
  · exact .inr (.inl ⟨tip,t,wide ht,meet⟩)
  · exact .inr (.inr ⟨tip,t,wide ht,meet⟩)
  exact .inl ⟨z+j.s.high,C,b',⟨lk,kr,fixed,sc,cb,g₀,act.before,act.short,mem,gone,spent⟩,
    fun t ht => clean t ⟨warm.trans ht.1,ht.2.trans (g₀ ▸ le_self_add)⟩⟩

end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.brim_worn_from
