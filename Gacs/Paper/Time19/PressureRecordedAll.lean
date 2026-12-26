module

public import Gacs.Paper.Time19.PressureLineCost
public import Gacs.Paper.Time19.PressureOneInk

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
variable {c : ℤ} {i k : Address e.j.s} {b q t u : Time} {r : Bool}

theorem recordedAll_proof : RecordedAll := by
  intro seed g e c u ok k h i left r j right
  have calm := calmAt_proof seed g e c u ok k h
  suffices ∀ n : ℕ, ∀ i : Address e.j.s, stepsApart i j = n → stands e c i u →
      ∀ t ≤ u, sweepRoom e.j.s (radius e c k u) n u t →
        further r j.val (limitAt e c i t r) from
    this _ i rfl left u le_rfl (h.budget seed ok left right)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a dist st t early price
    have active := (calm _ st _ early price.limit).1
    by_cases seen : further r j.val a.val
    · exact seen.trans (active.extendsFrom (active.ready seed ok.clear ok.cap early) r)
    obtain ⟨z,live,place,closer⟩ := ok.toward seed st right seen
    obtain ⟨q,qt,_,recent,_,act,_⟩ := recentRead seed (early.trans ok.cap)
      (ok.clear.earlier early) active
    have shorter : stepsApart z j < n := by omega
    have used : sweepRoom e.j.s (radius e c k u) (stepsApart z j) u q := by
      rw [←dist,closer] at price
      exact price.next recent
    have before := qt.le.trans early
    obtain ⟨prior,_,_⟩ := calm a st q before used.limit
    have other := (calm z live q before used.limit).1
    have pass := fromNeighbor prior active act other place (ok.clear a q before prior).1
      (before.trans ok.cap) (oneInk seed (before.trans ok.cap) (ok.clear.earlier before) prior other)
    rw [pass]
    exact ih _ shorter z rfl live q before used

theorem further.same {x y : ℤ} (h : further r x y) (k : further r y x) : x = y := by
  cases r <;> simp [further] at h k <;> omega

theorem recordedAll.eq (all : recordedAll e c u) (seed : Seeded) (ok : Ordered e c u)
    (left : stands e c i u) (right : stands e c k u) (r : Bool) :
    limitAt e c i u r = limitAt e c k u r := by
  obtain ⟨a,st,p⟩ := endpointAt seed ok.cap ok.clear left r
  obtain ⟨b,live,m⟩ := endpointAt seed ok.cap ok.clear right r
  exact further.same (by rw [←p];exact all k right r a st) (by rw [←m];exact all i left r b live)

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
