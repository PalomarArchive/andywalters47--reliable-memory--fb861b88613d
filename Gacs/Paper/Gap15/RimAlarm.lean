module

public import Gacs.Paper.Gap15.RimTick
public import Gacs.Paper.Gap15.RimPitch

/-! §20.2. The earliest unsafe age in a live row must be a first Compute. By then every pitch in that row is already in its next period. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

namespace WindowCost
open FinishSpan
variable {j : Stage p e}
namespace LiveWindow
variable (h : LiveWindow j o a b t k)

structure Alarm (j : Stage p e) (o : ℤ) (b t : Time) : Prop where
  before : ∀ v ∈ Set.Ico b t, benign j o v
  close : ∀ i < j.s.Q, j.s.compute ≤ atPitch j o t i + j.s.Q ∧
    atPitch j o t i ≤ j.s.compute+j.s.Q

theorem grid (d : ⌊u⌋₊ = ⌊v⌋₊) : atPitch j o u n = atPitch j o v n := by
  unfold atPitch stateRow
  rw [j.gridline _ u,j.gridline _ v,d]

include h
theorem firstAlarm (room : 400000000 ≤ j.s.plan.R) (bad : ¬ benign j o t) :
    ∃ v ∈ Set.Icc b t, Alarm j o b v := by
  have q := (stages j.s).1
  have early := (sizes j.s room).2.2
  have stable : ∀ u v, b ≤ u → u ≤ v → v ≤ t → ⌊u⌋₊ = ⌊v⌋₊ →
      ¬benign j o v → ¬benign j o u := by
    intro u v _ _ _ d later earlier
    apply later
    intro i on
    rw [←grid d]
    exact earlier _ on
  obtain ⟨u,v,l,d,r,no,safe⟩ := entry
    (not_not.mpr (show benign j o b from fun _ on => .inr (h.old on))) bad h.span stable
  have prev := not_not.mp (safe u ⟨l,d.1⟩)
  have prior : ∀ w ∈ Set.Ico b v, benign j o w := fun w date => not_not.mp (safe w date)
  unfold benign at no
  push Not at no
  obtain ⟨i,on,hot⟩ := no
  have now := (h.alive v ⟨l.trans d.1.le,r⟩).1.1
  have old := prev i on
  have move := h.tick on l d r
  have atCut : atPitch j o v i = j.s.compute := by
    unfold band at old hot
    dsimp only at move
    omega
  refine ⟨v,⟨l.trans d.1.le,r⟩,prior,?_⟩
  exact fun k hk => radial (s:=j.s) now (by omega) on atCut j.s.Q le_rfl k hk (by omega) (by omega)

end LiveWindow
end WindowCost

end Stage

end
end Gacs.Paper.Frontier

