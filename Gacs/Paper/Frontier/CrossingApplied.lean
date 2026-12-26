module

public import Gacs.Paper.Frontier.CrossingSingle
public import Gacs.Paper.Frontier.CrossingClosing

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Crossing
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Stage Stage.Ballot
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3600
set_option maxHeartbeats 1200000

variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ} {o : ℤ} {lo hi u t w : Time}
    {i k pivot : ℕ} {r : Fin 3}


variable {snap : Time}

theorem stored (b : Stretch j o lo hi pivot)
    (legal : received a j o lo hi false)
    (date : snap ∈ Set.Icc lo hi) (read : available a j o snap) :
    output a j o hi snap false := by
  intro i on bit
  have last := finishAge b on
  have valid := b.run on
  have cap := Ballot.notCut b.strip on b.time
  have range := stages j.s
  have costs := relative j.s
  have paid := funded a j
  unfold doneAt at paid
  have cell := read i on
  have cold := b.heated on date.1 date.2 (show j.s.compute ≤ heightAt j o i snap by omega)
  have run : MemberRun j.A (point j o i) snap hi :=
    ⟨j.ground,date.2,fun _ h => valid.live _ ⟨date.1.trans h.1,h.2⟩,
      fun _ h => valid.tests _ ⟨date.1.trans h.1,h.2⟩⟩
  exact onePitch bit run (fun _ h => cap _ ⟨date.1.trans h.1,h.2⟩)
    (fun _ _ before step endBound =>
      b.strip.monotone on (cold.le.trans before) step endBound)
    cell (by omega) (fun v h ok =>
      (legal i on v ⟨date.1.trans h.1,h.2.le⟩).2 (costs.1.trans ok))

/-- §§19.7, 19.11–12 on the actual receiver. The occupied
case combines the actual marked bit with the majority of the three
actual votes. Identifying those operands on a damaged strip is separate. -/
theorem proved : Target := by
  intro g K a δ j o u b pivot z line data scope
  refine ⟨recorded line data scope,snapshot line,?_⟩
  intro old snap date available
  have arm := recorded line data scope
  rw [decide_eq_false old] at arm
  have wrote := stored line arm date available
  exact ⟨wrote,fun _ clip cap => transfer line wrote clip cap⟩

#print axioms saved
#print axioms keptPitch
#print axioms proved

end
end Gacs.Paper.Frontier.WorkBand.Crossing
