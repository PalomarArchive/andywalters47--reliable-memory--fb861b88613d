module

public import Middle22.Quick
public import Mine.TracesRefill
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

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i k m n : ℕ} {a b c g o s t u v w z : Time}
  {r : Rims j.s}

namespace RecoveryWindow
variable {e : j.RecoveryWindow}

/-- The causes of the loss of a refill: at most 21 pitches behind an open side, or a mark and a side that
was linked less than 268 dwells before, or the full load. -/
theorem Refill.cause55 (h : e.Refill v k a t w) (f : funded j.s)
    (short : t ≤ a+((3090000:ℕ):Time)*j.s.high)
    (calm : h.unforged) :
    (∃ side, ¬supportsAt (Control.cells (j.readControl (Seventeen.baseAt j.A e.y k) t)) side ∧
      ((j.readControl (Seventeen.baseAt j.A e.y k) t).center.2.depth (!side)).val ≤ delta) ∨
    ∃ s, h.openOn s ∧
      ((∃ o ∈ Set.Icc a t, t ≤ o+267*j.s.high ∧ j.contact (Seventeen.baseAt j.A e.y k) s o) ∨
        ∃ o ∈ Set.Icc a t,
          (j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) o)).healing.val = healSpan) := by
  let x := Seventeen.baseAt j.A e.y k
  have dry : ∀ w ∈ Set.Icc a t, ¬((j.fields.repair (j.h x w)).doomed = true ∧
      j.s.U-2*j.s.Q < (j.fields.repair (j.h x w)).age.val) := calm
  have here : t ∈ Set.Icc a t := ⟨h.run.first,le_rfl⟩
  have m : (j.A.F (j.A.h x t)).kind = .member := h.run.live t here
  have size : 0 < j.s.Q := by have := (stages j.s).1; omega
  rcases departure (j.physical (atTime j.h t) x _ h.act.called) m h.gone with fin|⟨_,_,why⟩
  · have last : (j.A.F (j.A.h x t)).age.val = j.s.U-1 := fin.1.1
    have same : (j.fields.repair (j.h x t)).age.val = (j.A.F (j.A.h x t)).age.val :=
      congrArg (fun c => c.age.val) (j.fields.actor (j.h x t))
    have doom : (j.fields.repair (j.h x t)).doomed = true :=
      (congrArg (fun c => c.doomed) (j.fields.actor (j.h x t))).trans fin.2
    have st := stages j.s
    have shape : j.s.U = j.s.stop+4*j.s.Q := rfl
    exact (dry t here ⟨doom,by omega⟩).elim
  rcases why with ⟨side,blocked,_,thin|kind|final⟩|⟨hot,side,_,apart,bare⟩
  · exact .inl ⟨side,blocked,thin⟩
  · exact (kind m).elim
  · exact (dry t here final).elim
  have inner : ¬endCell side (j.markAt x t).toHead := fun q => bare (.inl ⟨m,q⟩)
  have cut : ¬j.contact x side t := fun q => by
    have pair := (actual_pair (portal:=j.portal) (fun _ => rfl) j.ground (h.run.tests t here) q).1
    exact apart ⟨pair.1,pair.2⟩
  refine .inr ⟨side,⟨hot,inner,cut⟩,?_⟩
  by_contra! none
  obtain ⟨gap,load⟩ := none
  have low : ∀ w ∈ Set.Icc a t, (j.fields.repair (j.h x w)).healing.val < healSpan := fun w hw => by
    have top := (j.fields.repair (j.h x w)).healing.isLt
    have : (j.fields.repair (j.h x w)).healing.val ≠ healSpan := load w hw
    omega
  by_cases long : a+267*j.s.high ≤ t
  · obtain ⟨g,hg⟩ := exists_add_of_le long
    have eq : a+g+267*j.s.high = t := by rw [hg]; ring
    refine (open_death55 (z:=a+g) f h.run le_self_add short low h.timer dry inner (fun w hw q => ?_) hot).ne
      eq.symm
    refine gap w ⟨le_self_add.trans hw.1,hw.2⟩ ?_ q
    rw [←eq]
    exact add_le_add_left hw.1 _
  have brief : t ≤ a+267*j.s.high := (not_le.mp long).le
  refine Bool.noConfusion ((open_hold h.run (brief.trans ?_) low (by rw [h.timer]; decide) dry
    (fun o r hit date => ?_) h.cold).symm.trans hot)
  · exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have ao : a ≤ o := by
    by_contra! early
    exact hit.stable a early date.1 h.fresh.born
  have ot : o ≤ t := hit.before.le.trans date.2
  have n : (j.A.F (j.A.h x o)).kind = .member := h.run.live o ⟨ao,ot⟩
  have inner' : ¬endCell side (j.markAt x o).toHead := by
    unfold endCell index at inner ⊢
    rw [j.stored f h.run ao ot,←j.stored f h.run h.run.first le_rfl]
    exact inner
  exact ⟨side,(member_exposed _ _ n).mpr ⟨fun q => gap o ⟨ao,ot⟩
    (brief.trans (add_le_add_left ao _)) (read_link q),inner'⟩⟩

end RecoveryWindow
end
end Gacs.Paper.Frontier.Stage
