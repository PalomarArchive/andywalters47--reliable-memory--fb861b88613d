module

public import Estuary23.Result
public import Gacs.Paper.Frontier.ShelterObserved

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Harbor
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Stage.Pending WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter
open scoped Classical
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 1700000
variable {g : Goal} {j : MachineStage g}
local notation "A" => Ribbon.receiver305 g

/-- Including the clear case, the actual output uses the designated flight. -/
theorem exactOutput (k : j.Task) (init : j.startBirth) (done : installed j init) :
    (decoded j.r j.h k.x k.v).2 = j.U.Tr (Shelter.arg g k
      (Shelter.select k GTargets.relight_bound init (Shelter.canonical k GTargets.relight_bound init))) := by
  have safe : protectedReads j.r j.h := fun _ _ =>
    Nineteen.transparent j.r j.h j.gridline j.ground.regular
      (j.guarded_handover (Assembly.receiver.room g) init)
  apply k.workCases
  · intro dry
    obtain ⟨D,b,ord,paid,_,out,wire,home,clear⟩ := realDecision g k init dry
    have fund := fundedStart j k (Assembly.receiver.room g) init dry
    have stamp := Loading.Post.firstCut A j k (Assembly.receiver.room g) init
    have fee := seed_date fund
    have lo := le_self_add.trans fee.le
    have q := (stages j.s).1
    have r : Range j k.x k.u D D := by
      refine ⟨ord,le_rfl,(stamp.2.1 _ lo fee.ge).2,b.strip,?_,.inl rfl⟩
      intro i on
      have age := b.late
      change ¬heightAt j k.x (j.s.Q/2) D + j.s.Q < j.s.U at age
      have dist : heightAt j k.x (j.s.Q/2) D ≤ heightAt j k.x i D + j.s.Q :=
        pitch_distance (s:=j.s) (n:=j.s.Q)
          (b.strip.rows D ⟨lo.trans ord,le_rfl⟩).2.1 on _ (by omega) (by omega) (by omega)
      unfold Level.U Level.stop Level.growing at age
      omega
    have cfg := Assembly.receiver.uniformAt g j.n
    obtain ⟨boot,steps,calls,effect,finish⟩ := wire.2.1
    let recd := watch Assembly.receiver g k out
    let w := recd.report (Assembly.receiver.blind g j.n) cfg.1 home clear boot steps calls effect finish
    have eq := Twenty.executed _ _ cfg.1 cfg.2 clear w.run
    have dep := (departing j k safe finish).1
    exact (congrArg Prod.snd dep).trans (eq.trans (congrArg j.U.Tr
      (wire.1.trans (selected init (decide (skip k GTargets.relight_bound init = 1)) r fund).symm)))
  intro wet
  exact congrArg Prod.snd (departing j k safe (done k wet)).1

end
end Gacs.Paper.Frontier.Cradle.Glass.Harbor
