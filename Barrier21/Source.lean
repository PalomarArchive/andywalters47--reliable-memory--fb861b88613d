module

public import Barrier21.Rewind
public import Gacs.Paper.Gap15.EarlierSlice
public import Gacs.Paper.S17.RimClock

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Barrier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Gap15 Seventeen Seventeen.Locus
open Stage Stage.Doom WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Damage
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {s : Level}
    {a b c d h l p q r t u v w z : Time} {m n i k : ℕ} {e : j.New} {D : Bool}

theorem Protected.slices (quiet : Protected j o D a b v)
    (none : ¬∃ i ≤ 120, ∃ t, traceEnd j.s b < t ∧ t ≤ v ∧
      Stock j o ((corridor j.s o D).place i) t (stepCost j.s)) :
    Slices j.A o (corridorBase j.s o D) D b v := by
  intro p t bp pt tv short
  have ap := le_self_add.trans (quiet.eq.le.trans bp)
  have ready := quiet.floor.trans ap
  refine ⟨corridor_sector j o D,pt,short,?_,?_,?_⟩
  · exact fun i on => j.quiet_column ((quiet.clear i on).inside ap tv) ready
  · exact fun i on _ date => j.quiet_see ((quiet.clear i on).inside ap tv) ready date.1 date.2
  intro i on u date x home old
  have uv := date.2.trans tv
  rcases le_or_gt u (traceEnd j.s b) with early|late
  · exact quiet.none on (bp.trans (le_self_add.trans date.1)) uv early ⟨home,old⟩
  exact none ⟨i,on,u,late,uv,home,old⟩

theorem Collapse.source (h₀ : Collapse j o c r v l b)
    (quiet : Protected j o D a b v) (current : Nineteen.cohort j.r j.h o v) :
    ∃ i ≤ 120, ∃ t, traceEnd j.s b < t ∧ t ≤ v ∧
      Stock j o ((corridor j.s o D).place i) t (stepCost j.s) := by
  by_contra none
  have room : b+1000000000*j.s.high+4000000000*j.s.high ≤ v := by
    apply le_trans _ (h₀.end_dry.trans h₀.finish)
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have final : belonging j.A o (corridorBase j.s o D) v := by
    obtain ⟨k,on,_,place⟩ := corridor_site (i:=0) j o D (by decide)
    have base : corridorBase j.s o D = Nineteen.place j.s o k := by
      simpa only [corridorBase,corridor,Locus.ray,Nat.cast_zero,zero_mul,add_zero] using place
    rw [base]
    exact Ridge.Sprout.stamped current on
  obtain ⟨t,lo,hi,present⟩ := Slices.earlier (quiet.slices none) (j.slice_bound (funds j))
    final le_self_add room
  exact h₀.flank D lo hi present

theorem return_date (last : LastStamp j o c v) (h₀ : Collapse j o c r v l b) :
    r+900000000*halfRead j.s ≤ traceEnd j.s b := by
  have early := h₀.early last
  unfold Doom.expiry at early
  rw [two_halves] at early
  have scale := huge j
  have pos := positive j.s
  unfold traceEnd
  rify at early pos scale ⊢
  linarith only [early,pos,scale]

end
end Gacs.Paper.Frontier.Cradle.Glass.Barrier
