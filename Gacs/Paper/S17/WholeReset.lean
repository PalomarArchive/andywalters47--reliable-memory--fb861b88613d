module

public import Gacs.Paper.S17.WholePin

/-! §§16.4 and 20.2. A genuine reset followed by a full protected period pays the lower clock bound. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

namespace Stage.Closed
open Fifteen
variable {p : Design} {d : ℝ} {j : Stage p d} (e : j.Closed) {side : Bool}

/-- Every uninterrupted successful segment supplies an actual
member run at the center, with both pulse directions thawed
from the point the 63 charged links have had time to clear. -/
theorem clean_lane
    (safe : ∀ dir i, i < Twelve.reach → ∀ t ∈ Set.Icc a b, guard j.M j.h (e.ray side dir i) t true)
    (order : a ≤ b)
    (run : ∀ t ∈ Set.Icc a b, e.Beam side t) :
    MemberRun j.A (e.lane side) a b ∧
      ∀ t ∈ Set.Ico (j.pinTime a Twelve.reach) b, (j.A.F (j.h (e.lane side) t)).frozen.val = 0 := by
  have every (dir : Bool) (i : ℕ) (k : i < Twelve.reach) :
      MemberRun j.A (e.ray side dir i) a b :=
    ⟨j.ground,order,fun t h => (run t h).cells dir i k.le,
      safe dir i k⟩
  constructor
  · rw [←e.ray_zero side false]
    exact every false 0 (by decide)
  intro t stamp
  have freed (dir : Bool) :
      ¬shortPin dir Twelve.reach (j.A.F (j.h (e.lane side) t)).frozen := by
    rw [←e.ray_zero side dir]
    exact j.rear_empty (e.ray side dir) stamp.1
      (fun i k => (every dir i k).during le_rfl (le_self_add.trans stamp.1) stamp.2.le)
      (fun i _ => e.ray_next side dir i)
      (fun i k w l => (run w ⟨l.1,l.2.trans stamp.2.le⟩).bonds dir i k)
  exact Stage.thaw (freed false) (freed true)

/-- A full young row need be exhibited for only two dwells.
There is no positive-age assumption for the active column,
even when an old correction was pending at the first date. -/
theorem reset_or_fast (f : Gap15.funded j.s) (date : e.u ≤ a) (limit : b ≤ e.v)
    (past : u+j.M.P.upper ≤ a)
    (previous : ∀ t ∈ Set.Ico u a, e.reading side t + j.s.Q < j.s.U)
    (young : e.reading side a + 4223 ≤ j.s.Q)
    (warm : j.warmRow e.y u b) (clean : j.pitchGuard e.y u b) :
    (∀ t ∈ Set.Icc u b, members j.r j.h e.y t ∧ e.reading side t + j.s.Q < j.s.U) ∨
    Nonempty (Fast j.r j.h j.c j.M e.u e.v) := by
  have inner := strict_slot j side
  by_cases safe : ∀ t ∈ Set.Icc u b, e.reading side t + j.s.Q < j.s.U
  · exact Or.inl (fun t h => ⟨j.whole_until f inner warm clean
      (fun w q => e.center_below (safe w ⟨q.1,q.2.le⟩)) h,safe t h⟩)
  right
  push Not at safe
  obtain ⟨v,hv,top⟩ := safe
  have av : a ≤ v := le_of_not_gt fun c => (previous v ⟨hv.1,c⟩).not_ge top
  have low : e.reading side a + j.s.Q < j.s.U := by
    unfold Level.U
    omega
  let P := fun z => (j.A.F z).age.val+j.s.Q < j.s.U
  obtain ⟨w,aw,wv,last,seen,pre⟩ := firstExit (P:=P) (x:=e.lane side)
    j.ground.regular.right j.ground.regular.finite av low (not_lt.mpr top)
  have wb := wv.trans hv.2
  have end' := wb.trans limit
  have cp : j.pitchGuard e.y u w :=
    fun k q t r => clean k q t ⟨r.1,r.2.trans wb⟩
  have wp : j.warmRow e.y u w := fun t h => warm t ⟨h.1,h.2.trans wb⟩
  have below (t : Time) (h : t ∈ Set.Ico u w) : e.reading side t + j.s.Q < j.s.U := by
    rcases lt_or_ge t a with l|l
    · exact previous t ⟨h.1,l⟩
    exact pre t l h.2
  have trace (t : Time) (k : t ∈ Set.Icc a w) : e.Beam side t :=
    e.beams (j.whole_until f inner wp cp (fun z l => e.center_below (below z l))
      ⟨(le_self_add.trans past).trans k.1,k.2⟩) side
  have laneSafe (dir : Bool) (i : ℕ) (h : i < Twelve.reach) (t : Time) (q : t ∈ Set.Icc a w) :
      guard j.M j.h (e.ray side dir i) t true := by
    rw [e.ray_address side dir h.le]
    exact cp _ (slot_address j side dir h.le).2 t ⟨(le_self_add.trans past).trans q.1,q.2⟩
  obtain ⟨r,cold⟩ := e.clean_lane laneSafe aw.le trace
  have uc (t : Time) (k : t ∈ Set.Icc a w) :=
    e.exterior_low f cp wp below (past.trans k.1) k.2
  have high : j.s.U ≤ e.reading side w+j.s.Q := le_of_not_gt seen
  have elapsed : j.pinTime a Twelve.reach ≤ w := by
    by_contra! short
    have q : e.reading side w ≤ j.s.Q := j.pin_upper r short.le uc young
    have := (stages j.s).1
    unfold Level.U at high
    omega
  have h := r.during le_self_add elapsed le_rfl
  have q := j.pin_upper (r.during le_rfl le_self_add elapsed) le_rfl
    (fun t k => uc t ⟨k.1,k.2.trans elapsed⟩) young
  have first : e.u ≤ j.pinTime a Twelve.reach :=
    date.trans le_self_add
  exact duration first end' h cold last q high

end Stage.Closed

end
end Gacs.Paper.Frontier
