module

public import Bind22.DawnOwnB
public import Mine.RefillCause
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

/-! Lives of own members off the centre of the row, with no use of dawn. A member that is not about to die lives 41
more dwells, and stands as long as its ties hold. An own member born after an absence has an own donor beside it that
is not about to die, and is in contact with it at birth; the contact lasts while both stand. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen Support
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n lo hi : ℕ} {a b c g o s t u v w x y z E T : Time}
  {e : j.RecoveryWindow} {r : Rims j.s} {dir side : Bool}

section
variable (q : e.Urgent i v c b) (f : funded j.s)
include q f

/-- An own member off the centre that is not about to die lives 41 more dwells. -/
theorem Urgent.awake_stays (on : k < j.s.Q) (lo : v+24*j.s.high ≤ z) (zo : z ≤ o)
    (hi : o ≤ v+60000000*j.s.high) (short : o < z+42*j.s.high) (own : e.Own_w k z)
    (awake : (j.cell (j.A.h (Seventeen.baseAt j.A e.y k) z)).2.death.dying = false)
    (ne : ¬Control.midway j.s (k:ℤ)) : member j.A (Seventeen.baseAt j.A e.y k) o := by
  by_contra no
  have live := (own_iff_w.mp own).1
  obtain ⟨w,zw,wo,sw,dead,alive⟩ := firstExit (x:=Seventeen.baseAt j.A e.y k)
    (P:=fun z => (j.A.F z).kind = .member) j.ground.regular.right j.ground.regular.finite zo live no
  have w6 := wo.trans hi
  have l23 : v+23*j.s.high ≤ z := (stride (by norm_num) v).trans lo
  obtain ⟨t,act,mem⟩ := outgoing zw (q.row_guard on (l23.trans zw.le) w6) sw (fun y h => alive y h.1 h.2)
  have tw := act.before
  have paid := j.no_announcement awake
  rcases le_total t z with l|l
  · have eqh := act.held z l zw
    have ix : e.Idx_w k t := by
      have h := (own_iff_w.mp own).2
      unfold Idx_w at h ⊢
      change index (j.A.F (j.A.h (Seventeen.baseAt j.A e.y k) z)).toCell.toHead = _ at h
      change index (j.A.F (j.A.h (Seventeen.baseAt j.A e.y k) t)).toCell.toHead = _
      rw [←eqh]
      exact h
    have ownt : e.Own_w k t := own_iff_w.mpr ⟨mem,ix⟩
    have lt23 : v+23*j.s.high ≤ t := by
      have : v+23*j.s.high+j.s.high < t+j.s.high := by
        calc v+23*j.s.high+j.s.high = v+24*j.s.high := by ring
          _ ≤ z := lo
          _ < w := zw
          _ < _ := act.short
      exact (lt_of_add_lt_add_right this).le
    have ready := (q.open_tie on lt23 (tw.le.trans w6) act ownt dead (own_calm ownt ne)).1
    have same : j.dieLeft (Seventeen.baseAt j.A e.y k) z = j.dieLeft (Seventeen.baseAt j.A e.y k) t := by
      unfold dieLeft; rw [eqh]
    omega
  have run := q.row_life on l23 l (tw.le.trans w6) (fun y hy => alive y hy.1 (hy.2.trans_lt tw))
  have ownt := (RecoveryWindow.own_run_w f run).mp own
  have ready := (q.open_tie on (l23.trans l) (tw.le.trans w6) act ownt dead (own_calm ownt ne)).1
  have := j.depth_credit run ((tw.le.trans wo).trans_lt short)
  omega

/-- An own member off the centre, not about to die at u, stands up to z when both its ties inside the row hold at
every date before z, from 41 dwells after u on, up to which it has stood. -/
theorem Urgent.donor_stays (on : k < j.s.Q) (lo : v+24*j.s.high ≤ u) (hi : z ≤ v+60000000*j.s.high)
    (own : e.Own_w k u) (awake : (j.cell (j.A.h (Seventeen.baseAt j.A e.y k) u)).2.death.dying = false)
    (ne : ¬Control.midway j.s (k:ℤ))
    (both : ∀ t, u+41*j.s.high ≤ t → t < z → (∀ y ∈ Set.Icc u t, member j.A (Seventeen.baseAt j.A e.y k) y) →
      (0 < k → e.tied (k-1) t) ∧ (k+1 < j.s.Q → e.tied k t)) :
    ∀ y ∈ Set.Icc u z, member j.A (Seventeen.baseAt j.A e.y k) y := by
  intro y hy
  by_contra no
  have live := (own_iff_w.mp own).1
  obtain ⟨w,uw,wy,sw,dead,alive⟩ := firstExit (x:=Seventeen.baseAt j.A e.y k)
    (P:=fun z => (j.A.F z).kind = .member) j.ground.regular.right j.ground.regular.finite hy.1 live no
  have wz := wy.trans hy.2
  have w6 := wz.trans hi
  have l23 : v+23*j.s.high ≤ u := (stride (by norm_num) v).trans lo
  rcases lt_or_ge w (u+42*j.s.high) with soon|late
  · exact dead (q.awake_stays f on lo uw.le w6 soon own awake ne)
  obtain ⟨t,act,-⟩ := outgoing uw (q.row_guard on (l23.trans uw.le) w6) sw (fun y h => alive y h.1 h.2)
  have tw := act.before
  have ut : u+41*j.s.high ≤ t := by
    have : u+41*j.s.high+j.s.high < t+j.s.high := by
      calc u+41*j.s.high+j.s.high = u+42*j.s.high := by ring
        _ ≤ w := late
        _ < _ := act.short
    exact (lt_of_add_lt_add_right this).le
  have ut' : u ≤ t := le_self_add.trans ut
  have run := q.row_life on l23 ut' (tw.le.trans w6) (fun y hy => alive y hy.1 (hy.2.trans_lt tw))
  have ownt := (RecoveryWindow.own_run_w f run).mp own
  obtain ⟨tl,tr⟩ := both t ut (tw.trans_le wz) run.live
  obtain ⟨-,cut|cut⟩ := q.open_tie on (l23.trans ut') (tw.le.trans w6) act ownt dead (own_calm ownt ne)
  · exact cut.2 (tl cut.1)
  exact cut.2 (tr cut.1)

variable (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
include init big

/-- No foreign cell near its last age at a pitch that is not sore. -/
theorem Urgent.mild_age (on : k < j.s.Q) (ok : ¬e.sore k) (hi : t ≤ v+60000000*j.s.high) :
    Seventeen.young j.A (Seventeen.baseAt j.A e.y k) (v+23*j.s.high) t := fun _ z₀ z₁ no live =>
  (Nat.le_add_right _ _).trans_lt (q.mild_young f init big on ok
    (q.land.drySide.le.trans (le_self_add.trans z₀)) (z₁.trans hi) no live)

/-- An own member of a pitch that is not sore, away at o from 26 dwells after the strike on, was born since from an
own donor beside it inside the row. The donor is not about to die at the read, and the two are in contact at the
birth. -/
theorem Urgent.own_birth (on : n < j.s.Q) (ok : ¬e.sore n) (lo : v+26*j.s.high ≤ o) (oy : o ≤ y)
    (hi : y ≤ v+60000000*j.s.high) (gone : ¬member j.A (Seventeen.baseAt j.A e.y n) o) (own : e.Own_w n y) :
    ∃ dir u x, o < x ∧ x ≤ y ∧ u < x ∧ x < u+j.s.high ∧ Restored j.A (Seventeen.baseAt j.A e.y n) dir u x y ∧
      j.FreshRun (Seventeen.baseAt j.A e.y n) x ∧ ¬member j.A (Seventeen.baseAt j.A e.y n) u ∧ e.Own_w n x ∧
      onward j.s n dir ∧ e.Own_w (Support.walk dir n 1) u ∧
      (j.cell (j.A.h (Seventeen.baseAt j.A e.y (Support.walk dir n 1)) u)).2.death.dying = false ∧
      j.contact (Seventeen.baseAt j.A e.y n) dir x := by
  have live := (own_iff_w.mp own).1
  have test := first_tests q.hit q.room on hi
  have age := q.mild_age f init big on ok hi
  obtain ⟨dir₀,u₀,x,ox,xy,born,run,fresh,-⟩ := reborn f test age live ((stride (by norm_num) v).trans lo) oy gone
  have new : member j.A (Seventeen.baseAt j.A e.y n) x := born.held _ ⟨le_rfl,xy⟩
  have latent := (born.born.issued new (j.protocol f).heal).1
  have away : ∀ z ∈ Set.Ico u₀ x, ¬member j.A (Seventeen.baseAt j.A e.y n) z := by
    intro z hz m
    have same := born.born.2.2.2 z hz
    unfold member at m
    rw [same,latent] at m
    exact Kind.noConfusion m
  have low : v+23*j.s.high ≤ u₀ := by
    have : v+23*j.s.high+j.s.high < u₀+j.s.high := by
      calc v+23*j.s.high+j.s.high = v+24*j.s.high := by ring
        _ ≤ v+26*j.s.high := stride (by norm_num) v
        _ ≤ o := lo
        _ < x := ox
        _ < _ := born.short
    exact (lt_of_add_lt_add_right this).le
  obtain ⟨s,_,-,-,-,⟨-,u,ux,xu,give⟩,-,meet⟩ := Entrance.before
    ⟨born.before,born.started,new,fun z z₀ z₁ => away z ⟨z₀,z₁⟩⟩ (j.protocol f) j.ground
    (tests_narrow test low le_rfl) xy (young_narrow age low le_rfl)
  have born' : Restored j.A (Seventeen.baseAt j.A e.y n) s u x y := ⟨ux,xu,born.started,give,xy,born.held⟩
  have ownx : e.Own_w n x := (RecoveryWindow.own_run_w f run).mpr own
  obtain ⟨off,don⟩ := q.own_donor_w f on (lo.trans ox.le) (xy.trans hi) born' ownx
  obtain ⟨latent',-,can,-,-⟩ := give.issued new (j.protocol f).heal
  rw [beside_walk_w off] at can
  refine ⟨s,u,x,ox,xy,ux,xu,born',fresh,?_,ownx,off,don,can.2.2.2.2.2.2.1,meet⟩
  intro m
  unfold member at m
  rw [latent'] at m
  exact Kind.noConfusion m

/-- The contact of a newborn with a neighbour at a pitch that is not sore lasts while both stand. -/
theorem Urgent.birth_link (on : n < j.s.Q) (off : onward j.s n dir) (ok : ¬e.sore (Support.walk dir n 1))
    (lo : v+26*j.s.high ≤ x) (hi : t ≤ v+60000000*j.s.high)
    (run : MemberRun j.A (Seventeen.baseAt j.A e.y n) x t) (fresh : j.FreshRun (Seventeen.baseAt j.A e.y n) x)
    (kept : ∀ w ∈ Set.Icc x t, member j.A (Seventeen.baseAt j.A e.y (Support.walk dir n 1)) w)
    (meet : j.contact (Seventeen.baseAt j.A e.y n) dir x) : j.contact (Seventeen.baseAt j.A e.y n) dir t := by
  have on' := walk_on_w on off
  have eq := beside_walk_w (j:=j) (x:=e.y) off
  have test := first_tests q.hit q.room on' hi
  have age := q.mild_age f init big on' ok hi
  have early : v+23*j.s.high+2*j.s.high ≤ x := by
    refine le_trans (le_of_eq ?_) ((stride (by norm_num : (25:Time) ≤ 26) v).trans lo)
    ring
  obtain ⟨z,zx,other,peer⟩ := Stage.peer_start f early test age le_rfl run.first (kept x ⟨le_rfl,run.first⟩) kept
  rw [←eq] at peer other
  exact Stage.grant_lock f run peer fresh other le_rfl zx run.first meet
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
