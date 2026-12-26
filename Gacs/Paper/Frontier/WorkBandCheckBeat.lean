module

public import Gacs.Paper.Frontier.WorkBandWritePulse

/-! §19.5. On the installed corrected decoder the old complementary encoder still runs every gate, with the charge for all the calls, in each of the 18 Legalize check windows. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


namespace Cycle
open Stage.Pending Loading


open Live.Parity.Height Live.Recover
open scoped Control
variable {installed : Literal (Receiver.plan 305) 128} {g : Goal} {K : ℕ}
    (a : Assembly.Sized g K installed) {δ : ℝ} (j : Stage a.design δ)
    {floorAge topAge : ℕ} (b : Serving.Deck j o lo hi pivot floorAge)

namespace Legal
variable {d : ℕ} {c : ℕ → ℕ → Time} {h : Fin 6} {u' : Fin 3}

def shape (s : Level) (v : Fin 3) := Header.atLevel s (Slot.check v.val)
def dst (v : Fin 3) := Live.low (Slot.check v.val)
def pulseStart (s : Level) (h : Fin 6) (v : Fin 3) :=
  Pulse.endAge s (writeAge s h v)

theorem writeVisit (s : Level) (h : Fin 6) (v : Fin 3)
    (big : 400000000 ≤ s.plan.R) (left : writeAge s h v ≤ d)
    (right : d < writeAge s h v + (localVisit s 0).code) :
    (localVisit s i).compute (Live.clock s d) = (localVisit s i).comp false
      Slot.decoded (Slot.check v.val) (d-writeAge s h v) := by
  have p := (Warp.scheduled (Loading.paid (s:=s) i big)
    (h,v) (n:=d-writeAge s h v) (by
      change d-writeAge s h v < (localVisit s 0).code;omega)).1
  have e : Warp.first (localVisit s i) (h,v) = writeAge s h v := rfl
  rw [e,Nat.add_sub_of_le left] at p
  exact p

theorem costCheck (v : Fin 3) :
    Pulse.Paid j.s (shape j.s v) (dst v) (localVisit j.s 0).code :=
  Pulse.header a.scale (by unfold Slot.check;omega)

include b

theorem stageEdges (h : Fin 6) (v : Fin 3) :
    j.s.compute ≤ writeAge j.s h v ∧
    pulseStart j.s h v + 3*(shape j.s v).duration ≤
      writeAge j.s h v + (localVisit j.s 0).code ∧
    writeAge j.s h v + (localVisit j.s 0).code < j.s.process := by
  have h₀ := Warp.range (localVisit j.s 0) (h,v)
  have h₁ := Warp.space (Loading.paid (s:=j.s) 0 b.room)
  have h₂ := (costCheck a j v).price
  refine ⟨h₀.1,?_,h₀.2.2.trans_lt ((Nat.le_add_right _ _).trans_lt h₁)⟩
  unfold pulseStart Pulse.endAge
  omega

theorem encodeBeat (h : Fin 6) (v : Fin 3) {z : ℕ} (e : z < (shape j.s v).duration) :
    Serving.Beat j o lo hi (pulseStart j.s h v + 3*z) ((shape j.s v).phase (dst v) z) := by
  have paid := costCheck a j v
  have safe := Pulse.dedicated paid.toDedicated z
  obtain ⟨low,room,last⟩ := stageEdges a j b h v
  have start : writeAge j.s h v ≤ pulseStart j.s h v := Nat.le_add_right _ _
  refine ⟨by omega,by omega,safe,?_⟩
  intro i on k ok q t date fin call left right
  let x := heightAt j o i q
  let use := x-writeAge j.s h v
  have step := writeVisit (i:=i) j.s h v b.room (d:=x) (by unfold x;omega) (by unfold x;omega)
  have effect := writePulse a j b on date fin call (by omega) (by omega) step ok
  have pat : putCheck j.s v use i =
      if x = pulseStart j.s h v + 3*z+1 then (shape j.s v).phase (dst v) z i else {} := by
    rw [unchangedWriter _ _ _ h v]
    exact Pulse.gate (start:=writeAge j.s h v) (lo:=dst v) paid.size z e left right _
  change (putCheck j.s v use i).move k = none → _ at effect
  rw [pat] at effect
  have key := safe i on
  by_cases fire : x = pulseStart j.s h v + 3*z+1
  · rw [ite_eq_left fire] at effect
    rw [ite_eq_left (show heightAt j o i q = _ from fire)]
    refine effect (key.1.2.2 k) ?_
    by_cases idle : ((shape j.s v).phase (dst v) z i).action k = .keep
    · rw [idle];trivial
    exact Pulse.lift (key.2 k idle).2 fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩
  rw [ite_eq_right fire] at effect
  rw [ite_eq_right (show ¬ heightAt j o i q = _ from fire)]
  exact effect rfl trivial

theorem checkPlayed (obs : Serving.Bounded j o lo hi c floorAge topAge) (h : Fin 6) (v : Fin 3)
    (bottom : floorAge ≤ pulseStart j.s h v)
    (top : pulseStart j.s h v + 3*(shape j.s v).duration ≤ topAge) :
    (shape j.s v).Phase (dst v) (Serving.trace j o c (pulseStart j.s h v)) 0 :=
  by
    exact Serving.sampled b obs bottom top (fun _ e => encodeBeat a j b h v e)

end Legal
end Cycle

end
end Gacs.Paper.Frontier.WorkBand


