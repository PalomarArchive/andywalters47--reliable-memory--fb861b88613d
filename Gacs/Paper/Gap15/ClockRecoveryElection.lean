module

public import Gacs.Paper.Gap15.ClockRecoveryRestart

/-! G · §17.2 → §20.2. A direct vote or changed maintenance transfer survives an interruption if the column remained an unstruck member. If it starts low, the fresh passage alone suffices. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m : ℕ} {i j : Event}


namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)


variable {w r₀ : Time} {i : ℕ}


open Gap15 Fifteen



open Ballot
namespace Restart
variable {e : j.Pending} (q : e.Restart w b a t k)
include q

theorem electors (f : funded j.s) (room : 400000000 ≤ j.s.plan.R)
    (cost : 3*j.s.high ≤ w) (fresh : e.freshRow w)
    {panel : Panel j} (law : readsFrom j panel)
    (on : i < j.s.Q)
    (ok : Ballot.reached j e.y a i →
      (∀ z ∈ Set.Icc (seedAt j.s w) t, guard j.M j.h (Nineteen.place j.s e.y i) z true) ∧
      ∀ z ∈ Set.Icc b a, member j.A (Nineteen.place j.s e.y i) z) :
    recorded j panel (Nineteen.place j.s e.y i) (seedAt j.s w) t
      (stateRow j.r j.h e.y t i).doomed := by
  let x := Nineteen.place j.s e.y i
  have ac := (q.order cost).1.trans q.back
  have high := Ballot.above (e.body f q.high.2.1).localize on room q.high.2.2.2.1 q.high.2.1.2.1
  by_cases ready : Ballot.reached j e.y a i
  · obtain ⟨dry,live⟩ := ok ready
    have inner : MemberRun j.A x b a :=
      ⟨j.ground,q.back,live,fun _ h => dry _ ⟨(q.order cost).1.trans h.1,h.2.trans (q.order cost).2⟩⟩
    have all := fun z (date : z ∈ Set.Icc (seedAt j.s w) t) =>
      q.through f room cost fresh on inner ready date
    have pass : MemberRun j.A x (seedAt j.s w) t :=
      ⟨j.ground,ac.trans (q.order cost).2,fun z h => (all z h).1,dry⟩
    have safe : ∀ z ∈ Set.Icc (seedAt j.s w) t, ageAt j x z < j.s.U-1 :=
      fun z h => (all z h).2
    have low : ageAt j x (seedAt j.s w)+1 < j.s.process := by
      have sz := patch_size (s:=j.s) room
      obtain ⟨row,cold⟩ := fresh _ ⟨le_rfl,le_self_add.trans (seed_date cost).le⟩
      have gap := pitch_distance (n:=j.s.Q) row.2.1
        (by omega : j.s.Q/2 < j.s.Q) i on (by omega) (by omega)
      change 4*(stateRow j.r j.h e.y (seedAt j.s w) (j.s.Q/2)).age.val ≤ 3*j.s.Q at cold
      change (stateRow j.r j.h e.y (seedAt j.s w) i).age.val+1 < j.s.process
      have := (Ballot.margin j.s room).1
      omega
    exact Ballot.record law pass safe (fun z h => q.notLast f room fresh on inner ready h) low high
  unfold Ballot.reached at ready
  have strip := e.body f q.high.2.1
  have pass := column strip.localize on q.high.2.1.2.1
  have safe := notCut strip.localize on q.high.2.1.2.1
  have low := lt_of_not_ge ready
  exact (Ballot.record law pass safe (Ballot.notLast strip.localize on) low high).widen ac

end Restart

end Stage.Pending

end
end Gacs.Paper.Frontier
