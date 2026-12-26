module

public import Gacs.Paper.Time19.PressurePrevious

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {g : Goal} {e : Round g}
variable {y : ℤ} {r : Bool} {q t : Time} {k : ℕ}
theorem wishPast (seed : Seeded) (guard : coreGuard (installed g).plan e.j.n e.x y)
    (time : q ≤ e.stop) (live : (e.j.data y q).kind = .germ)
    (wish : (e.j.data y q).sprout.wish r = .germ) :
    threshold (e.j.data y q) ≤ (e.j.data y q).core.val.age.val+1 := by
  obtain ⟨u,_,early,_,step⟩ := priorHere (seed g e.j) guard time (by rw [live];decide)
  obtain ⟨old,growth,_⟩ := step.germWants live r wish
  have h := strictStage seed g e y guard u ((le_self_add.trans early).trans time) old
  obtain ⟨_,start,stop⟩ := captured step old live
  have same : stageUpdate (e.j.data y u).core.val = (e.j.data y u).core.val :=
    ite_eq_right (fun e => growth.2.ne e.2)
  have fixed : threshold (e.j.data y q) = threshold (e.j.data y u) := by
    change (e.j.data y q).core.val.stageStart = (stageUpdate (e.j.data y u).core.val).stageStart at start
    change (e.j.data y q).core.val.stageEnd = (stageUpdate (e.j.data y u).core.val).stageEnd at stop
    rw [threshold,start,stop,same];rfl
  rw [fixed,(readout step old live).2.1]
  exact (h.beyond growth).trans (Nat.add_le_add_right (advances (i:=sight e.j y u) old) _)

theorem olderNotBorn (seed : Seeded) (space : near (installed g).plan e.j.n e.x y)
    (byThen : q ≤ e.stop) (step : Follows (sight e.j y q) (e.j.data y t))
    (was : (e.j.data y q).kind = .latent)
    (before : beforeSize (e.j.data y t)) (phase : 2 ≤ agePhase (e.j.data y t)) : False := by
  let i := sight e.j y q
  rcases step.germ was before.1 with fresh|⟨r,z,c,germ,_,copy⟩
  · have eq : (e.j.data y t).core.val.age.val = 0 := congrArg (fun x => x.age.val) fresh
    unfold agePhase at phase
    omega
  have wish : (i.side r).2.sprout.wish (!r) = .germ := c.1.2.2
  have on : (i.side r).2.kind = .germ := germ
  have past : threshold (i.side r).2 ≤ (i.side r).2.core.val.age.val+1 := by
    rcases actualSide e.j y q r with vacancy|⟨w,near,_,eq⟩
    · change (i.side r).2 = _ at vacancy
      rw [vacancy] at on
      exact Kind.noConfusion on
    change (i.side r).2 = _ at eq
    rw [eq] at wish on ⊢
    exact wishPast seed (nextInside _ space near) byThen on wish
  have same : (e.j.data y t).core.val = animate i.center.2.core.val (i.side r).2.core.val .germ z :=
    copy
  have low := before.2
  unfold threshold at low
  rw [same] at low
  exact low.not_ge past

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
