module

public import Gacs.Paper.Frontier.ShelterBootGoal
public import Gacs.Paper.Frontier.ShelterCalls

/-! §§8–9. Follow the actual loader on either protected pass.
The first decoder begins after the observation start. Only inputs
on the travelling read wedges are required. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading Loading.Adj
set_option maxRecDepth 3800
set_option maxHeartbeats 1600000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}



namespace Record

theorem beforeInit (p : Record e r) : launchRoom j e.x p.a r := by
  intro n on
  have size := p.core.size
  have site : p.i < j.s.Q := Nat.lt_of_succ_lt p.core.inner.2
  have di : heightAt j e.x n p.a ≤ heightAt j e.x p.i p.a + j.s.Q :=
    pitch_distance (s:=j.s) (n:=j.s.Q)
      (p.run.passage.strip.rows p.a ⟨le_rfl,p.within.2.1.le⟩).2.1 site n on (by omega) (by omega)
  rw [p.early] at di
  have large := (interval j.s r p.run.passage.room).2.2.2
  unfold beginRound at di
  unfold WorkBand.threshold
  omega

theorem inside (p : Record e r) : p.run.Inside e :=
  ⟨rfl,fun i on => p.within.1.trans (le_self_add.trans (p.run.launch i on).warm.le),
    p.run.endDate.trans p.within.2.2⟩

end Record

theorem fromPins :  ∀ (g : Goal) {j : Stage (Assembly.receiver.design g) g.val}
    (e : j.Task) (restore : GTargets.actual) (init : j.startBirth) (q : Choice),
    let p := read e restore init q.other
    let w := select e restore init q
    let r := alternative (skip e restore init) q.other
    Feeds j e.x p.a p.b r (arg g e w) →
    (watch Assembly.receiver g e (report g e w)).starts := by
  intro g j e restore init q p w r raw
  have eq := sized (Ribbon.receiver305 g)
  have starts := bootAt Assembly.receiver g p.run e (arg g e w) (projected g e w)
    p.beforeInit eq p.inside raw (Shelter.proper g e w).2.1
  intro x spine
  have date : w.clock x 0 = p.run.dates x 0 := by
    change (↑(min p.run.stop (max (p.run.boot x.toNat) 0)):Time) =
      (↑(min p.run.cut (max (p.run.boot x.toNat) 0)):Time)
    rw [p.ends]
  have tape := starts x spine
  change workTape Assembly.receiver g j.n
      (j.h (e.x+x*j.M.B) (min e.v (max e.u (w.clock x 0)))) = _
  rw [date]
  exact tape

theorem boot : BootGoal := by
  intro g j e restore init q _ _ _ raw
  exact fromPins g e restore init q (raw.read (sized (Ribbon.receiver305 g)))

#print axioms boot
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
