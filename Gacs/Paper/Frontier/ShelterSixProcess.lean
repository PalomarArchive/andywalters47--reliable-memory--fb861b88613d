module

public import Gacs.Paper.Frontier.ShelterSixCross

/-! A protected Process band on this ascent pays the service of every
pitch from the overlay through the last encoder write. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
namespace Six
variable {D : Design} {δ : ℝ} {j : Stage D δ} {e : j.RecoveryWindow}
    {r k : Fin 3} {i : ℕ} {t v a b : Time}

theorem service (z : Ascent e i t) (room : 400000000 ≤ j.s.plan.R)
    (p : Pitches e i t r a b) (dry : ¬risk e a b) : Service e i r a b := by
  have strip := (Gate.sound z room p.enter p.exit p.order dry).1
  have pos : i < j.s.Q := Nat.lt_of_succ_lt z.core.inner.2
  have late (q : ℕ) (on : q < j.s.Q) : untilEnd j.s r < heightAt j e.y q b := by
    have bound : heightAt j e.y i b ≤ heightAt j e.y q b + j.s.Q :=
      pitch_distance (s:=j.s) (n:=j.s.Q)
        (strip.rows b ⟨p.order.le,le_rfl⟩).2.1 on i pos (by omega) (by omega)
    rw [p.exit.age] at bound
    unfold stop at bound
    omega
  have early (q : ℕ) (on : q < j.s.Q) : heightAt j e.y q a + 7000 < active j.s r := by
    have bound : heightAt j e.y q a ≤ heightAt j e.y i a + j.s.Q :=
      pitch_distance (s:=j.s) (n:=j.s.Q)
        (strip.rows a ⟨le_rfl,p.order.le⟩).2.1 pos q on (by omega) (by omega)
    rw [p.enter.age] at bound
    unfold start active at bound
    unfold active
    have := z.core.size
    rw [show (localVisit j.s 0).gap = 120*j.s.Q from rfl] at bound ⊢
    omega
  have ok := deck strip room (duration z p) early
  exact ⟨ok,cuts ok late⟩

theorem schedule (z : Ascent e i t) (room : 400000000 ≤ j.s.plan.R) :
    Nonempty (Schedule e) := by
  choose ca cb compute using z.bands room
  choose pa pb run using gates z room
  refine ⟨⟨i,t,z,ca,cb,pa,pb,compute,run,spaced ?_,spaced ?_,?_,fun r => service z room (run r)⟩⟩
  · intro r k h u left v right
    exact far z (compute r).right (compute k).left (gap _ z.core.size room h) left right
  · intro r k h u left v right
    exact far z (run r).exit (run k).enter (between _ z.core.size h) left right
  rintro r k ⟨u,hu,p,q⟩ ⟨v,hv,m,n⟩
  exact far (a:=ca r) (d:=pb k) (u:=u) (v:=v) z (compute r).right (run k).enter
    (prior _ _ _ z.core.size) ⟨p,q⟩ ⟨m,n⟩ (Twenty.brief j.r j.h e.guarded hu hv)

theorem six : Target := by
  intro g j e repair init
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  have safe := j.guarded_handover (Assembly.receiver.room g) init
  let q := completed e
  have visible : protectedReads j.r j.h := fun _ _ =>
    transparent j.r j.h j.gridline j.ground.regular safe
  obtain ⟨i,t,z⟩ := climb q.window room (captured_first j.gridline visible e.openAt e.event)
    (fun _ site => q.forced_late site safe) (repair.closed g j init q)
  exact schedule z room

#print axioms six

end Six
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
