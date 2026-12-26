module

public import Gacs.Paper.S17.LaneDrift

/-! §16.4 → §20.2. Keep the central working interval intact up to the first high clock mark. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

open Fifteen
namespace Stage.Closed
variable {p : Design} {d : ℝ} {j : Stage p d} (e : j.Closed) {side : Bool}

/-- The two startup ages leave exactly the previously proved
drift allowance before pulse clearing. -/
def young_lane (side : Bool) (a : Time) :=
  4287 ≤ e.reading side a ∧ e.reading side a+4223 ≤ j.s.Q

/-- During clearing the physical variation bound keeps the
clock away from zero. Thereafter the cold update does so. -/
theorem kept_lower (quiet : e.free side) (date : e.beginWatch ≤ a)
    (limit : t+3*j.M.P.upper ≤ e.v) (t₀ : a ≤ t)
    (low : e.young_lane side a)
    (notLate : ∀ v ∈ Set.Ico a t, e.reading side v + j.s.Q < j.s.U)
    (seen : ∀ v ∈ Set.Icc a t, e.Beam side v) :
    Twelve.reach < e.reading side t := by
  obtain ⟨r,clk⟩ := e.cold_lane quiet date limit t₀ seen
  rcases le_total t (j.pinTime a Twelve.reach) with h|h
  · exact (j.pin_age r h low.1 low.2).1
  have x := (j.pin_age (r.during le_rfl le_self_add h) le_rfl low.1 low.2).1
  refine j.cold_stays (r.during le_self_add h le_rfl) clk ?_ x
  intro w k
  have before := notLate w ⟨le_self_add.trans k.1,k.2⟩
  change e.reading side w < j.s.U-1
  have := (stages j.s).1
  omega

/-- Only the outermost two sites need continued membership.
The starting contacts are inspected for two upper dwells,
strictly less at an earlier target. -/
def first_contacts (side : Bool) (a b : Time) :=
  ∀ v ∈ Set.Icc a b, v < a+2*j.M.P.upper → e.Beam side v

def flanks (side : Bool) (a b : Time) :=
  ∀ r v, a+2*j.M.P.upper ≤ v → v ≤ b → member j.A (e.ray side r Twelve.reach) v

/-- Induct on the real rows including cuts at noninteger
dates. Loss of any one of the inner 125 sites, loss of any
internal edge and a wrap through zero are all excluded. -/
theorem kept_through (f : Gap15.funded j.s) (quiet : e.free side)
    (date : e.beginWatch ≤ a) (limit : b+3*j.M.P.upper ≤ e.v)
    (low : e.young_lane side a)
    (early : e.first_contacts side a b) (rim : e.flanks side a b)
    (notLate : ∀ v ∈ Set.Ico a b, e.reading side v + j.s.Q < j.s.U)
    (stamp : t ∈ Set.Icc a b) : e.Beam side t := by
  let P (c : Config ℤ j.L.S) :=
    (∀ r i, i ≤ Twelve.reach → (j.A.F (c (e.ray side r i))).kind = .member) ∧
    (∀ r i, i < Twelve.reach → siblings (j.A.F (c (e.ray side r i))).toCell
      (j.A.F (c (Gap15.near j.A (e.ray side r i) r))).toCell r) ∧
    Twelve.reach < (j.A.F (c (e.lane side))).age.val
  have here (u : Time) : P (atTime j.h u) ↔ e.Beam side u ∧ Twelve.reach < e.reading side u :=
    ⟨fun q => ⟨⟨q.1,q.2.1⟩,q.2.2⟩,fun q => ⟨q.1.cells,q.1.bonds,q.2⟩⟩
  suffices P (atTime j.h t) from ((here _).mp this).1
  refine row_induction (g:=j.h) (grid p.qread j.w j.n) P ?_ stamp
  intro u h past
  have old (w : Time) (k : w ∈ Set.Ico a u) := (here w).mp (past w k)
  have time := (add_le_add_left h.2 _).trans limit
  have clip (w : Time) (k : w ∈ Set.Ico a u) :=
    notLate w ⟨k.1,k.2.trans_le h.2⟩
  have now : e.Beam side u := by
    rcases lt_or_ge u (a+2*j.M.P.upper) with l|l
    · exact early u h l
    exact e.keep f quiet date time l (fun _ k => (old _ k).1)
      (fun _ k => ⟨(old _ k).2,clip _ k⟩) (fun r => rim r u l h.2)
  refine (here _).mpr ⟨now,e.kept_lower quiet date time h.1 low clip ?_⟩
  rintro w ⟨lo,hi⟩
  rcases hi.eq_or_lt with rfl|l
  · exact now
  exact (old w ⟨lo,l⟩).1

end Stage.Closed

end
end Gacs.Paper.Frontier
