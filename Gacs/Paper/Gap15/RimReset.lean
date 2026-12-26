module

public import Gacs.Paper.Gap15.RimAlarm

/-! §20.2. A reset through the gap between the two allowed age bands is an actual last-age to zero step. At the last all-young crossing one pitch has age zero. -/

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


def lowAt (j : Stage p e) (o : ℤ) (u : Time) (i : ℕ) :=
  atPitch j o u i ≤ j.s.compute+j.s.Q

theorem sameLow (d : ⌊u⌋₊ = ⌊v⌋₊) : lowAt j o u n ↔ lowAt j o v n := by
  unfold lowAt
  rw [grid d]

theorem headroom (s : Level) : s.compute+4*s.Q ≤ s.U :=
  add_le_add (le_self_add.trans (le_self_add.trans le_self_add) : s.compute ≤ s.stop) le_rfl

theorem regular (row : Nineteen.cohort j.r j.h o v)
    (mode : (∀ i < j.s.Q, ¬ lowAt j o v i) ∨ (∀ i < j.s.Q, lowAt j o v i)) :
    members j.r j.h o v := by
  refine ⟨row.1,⟨row.1.1,?_⟩,row.2⟩
  intro i g
  rcases (row.1.1.2 i g).2.2.1 with a|a
  · exact a.1
  change i+1 < j.s.Q at g
  have cross : @straddle j.s (stateRow j.r j.h o v i) (stateRow j.r j.h o v (i+1)) := a.crossing
  have q := (stages j.s).1
  have cap := headroom j.s
  have ni : i < j.s.Q := by omega
  exfalso
  rcases mode with high|low
  · have r := high i ni
    have s := high _ g
    unfold lowAt atPitch straddle cutPair at *
    omega
  have r := low i ni
  have s := low _ g
  unfold lowAt atPitch straddle cutPair at *
  omega

include h
theorem startOld (on : n < j.s.Q) : ¬lowAt j o b n := by
  have q := (stages j.s).1
  have cap := headroom j.s
  have old := h.old on
  unfold lowAt
  omega

theorem reset (on : n < j.s.Q) (lo : b ≤ u) (pair : adjacentDates u v) (hi : v ≤ t)
    (past : ¬lowAt j o u n) (now : lowAt j o v n) :
    atPitch j o u n = j.s.U-1 ∧ atPitch j o v n = 0 := by
  have e := h.tick on lo pair hi
  dsimp only at e
  unfold lowAt at *
  omega

theorem firstReset (alarm : Alarm j o b t) :
    ∃ u ∈ Set.Icc b t, members j.r j.h o u ∧ highRow j.r j.h o u ∧
      ∀ i < j.s.Q, ¬lowAt j o u i := by
  let P (z : Time) := ∃ i < j.s.Q, lowAt j o z i
  have q := (stages j.s).1
  have on : 0 < j.s.Q := by omega
  have early : ¬P b := fun ⟨_,g,f⟩ => h.startOld g f
  have late : P t := ⟨0,on,(alarm.close 0 on).2⟩
  have stable : ∀ u v, b ≤ u → u ≤ v → v ≤ t → ⌊u⌋₊ = ⌊v⌋₊ → P v → P u := by
    rintro u v _ _ _ e ⟨i,k,r⟩
    exact ⟨i,k,(sameLow e).mpr r⟩
  obtain ⟨u,v,bu,d,vt,present,wait⟩ := entry early late h.span stable
  have before (i : ℕ) (on : i < j.s.Q) : ¬lowAt j o u i :=
    fun r => wait u ⟨bu,d.1⟩ ⟨i,on,r⟩
  obtain ⟨i,inside,new⟩ := present
  have cut := (h.reset inside bu d vt (before i inside) new).1
  have dt := d.1.le.trans vt
  have m := regular (h.alive _ ⟨bu,dt⟩).1 (.inl before)
  have c : j.s.Q / 2 < j.s.Q := by omega
  have near := pitch_distance (s:=j.s) (n:=j.s.Q/2) m.2.1 c i inside (by omega) (by omega)
  refine ⟨u,⟨bu,dt⟩,m,?_,before⟩
  change 4*j.s.U ≤ 4*(stateRow j.r j.h o u (j.s.Q/2)).age.val + 3*j.s.Q
  unfold atPitch at cut
  omega

end LiveWindow
end WindowCost

end Stage

end
end Gacs.Paper.Frontier

