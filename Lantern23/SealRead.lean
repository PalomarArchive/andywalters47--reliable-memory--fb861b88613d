module

public import Lantern23.EndReserve
public import Lantern23.Ink

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Soundings.Cove
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Access Live.Desk Live.Parity Template
open scoped Classical Control Template.Eval
open Stage Gap15 Seventeen.Locus Stage.Pending WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter
open WorkBand.Cycle.Shelter.Duet
noncomputable section
set_option maxRecDepth 4600
set_option maxHeartbeats 2800000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New}
  {init : j.startBirth} {r : Row j e} {h t V : Time} {i : ℕ} {k : Fin 3}
  {p : Slot r init} {q : Duet.Any.Record p.p k}

theorem readThrough (band : HighSea.ReadEnd p h V)
    (matchesAt : Voices p.s p.f.vote.arg q) (written : Shown p.s)
    (guard : clear p.p i) :
    q.a ≤ h ∧
    ∀ t ∈ Set.Icc q.a V, j.s.process < heightAt j p.p.y i t →
      ∃ u ∈ Set.Ico q.a t,
        j.h (point j p.p.y i) u = j.h (point j p.p.y i) t ∨
        (PhysicalRead j.A (point j p.p.y i) u t ∧
          j.s.process ≤ heightAt j p.p.y i u ∧
          (j.cell (j.h (point j p.p.y i) u)).2.result = Eval.marked (j.U.Tr p.f.vote.arg).1) := by
  have on := lt_of_le_of_lt (Nat.le_add_right i _) (Nat.lt_of_succ_lt guard.1.2)
  have pivot := Nat.lt_of_succ_lt p.s.above.core.inner.2
  have launch := p.s.compute k
  have room := q.run.passage.room
  constructor
  · rw [matchesAt.fit.2.1]
    by_contra! later
    have low := launch.left.earlier h band.lo later
    have high := ((band.window p.s.pivot pivot).2 h ⟨le_rfl,le_self_add.trans band.length.le⟩).2.1
    change heightAt j p.p.y p.s.pivot h < _ at low
    change _ < heightAt j p.p.y p.s.pivot h at high
    obtain ⟨_,inc,cut⟩ := roundRange j.s k room
    omega
  intro w atW high
  have base := (prepared matchesAt.fit guard).1
  have run := base.1.during le_rfl atW.1 (atW.2.trans band.summit)
  have small : heightAt j p.p.y i q.a+1 < j.s.process := by
    have pay := q.run.passage.small on
    have right := (WorkBand.interval j.s k room).2.2.1
    omega
  have ok : ∀ x ∈ Set.Icc q.a w, heightAt j p.p.y i x < j.s.U-1 := by
    intro x atX
    rcases (atX.2.trans atW.2).eq_or_lt with eq|lt
    · subst x; exact band.endReserve i on
    exact base.2.1 _ ⟨atX.1,lt.trans_le band.summit⟩
  rcases WorkBand.Decision.lastVoteRead j run ok small high with
    ⟨u,within,same⟩|⟨u,within,act,above⟩
  · exact ⟨u,within,.inl same⟩
  exact ⟨u,within,.inr ⟨act,above,voted matchesAt written guard
    ⟨within.1,within.2.trans_le (atW.2.trans band.summit)⟩ above⟩⟩

#print axioms readThrough
end
end Gacs.Paper.Frontier.Cradle.Glass.Soundings.Cove
