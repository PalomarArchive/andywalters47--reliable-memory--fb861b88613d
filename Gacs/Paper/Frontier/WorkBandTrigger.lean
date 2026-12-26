module

public import Gacs.Paper.Frontier.WorkBandSeedDate

/-! §16.4 and §19.5. A directly clear task with a clear outer arm band reaches its late decision on the real center, within the observation, with the paid lead time. No completed trace, alignment or ballot is assumed. -/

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

open Stage.Pending
variable (j : Stage D δ) (e : j.Task)
  (room : Lift21.wideEnough ≤ j.s.plan.R) (init : j.startBirth)
  (clear : e.clearWork)
include room init clear

variable (quiet : j.clearBand e.x (leadIn j.s e.u) e.v)
include quiet


theorem trigger :
    let a := seedAt j.s e.u
    ∃ t, Stretch j e.x a t (j.s.Q/2) ∧ e.u ∈ Set.Icc a t ∧
      a+(lead j.s:Time)*j.s.high ≤ t ∧ t ≤ e.v := by
  intro a
  have big := room_of_width _ room
  have open₀ : protectedReads j.r j.h := fun _ _ =>
    Nineteen.transparent j.r j.h j.gridline j.ground.regular
      (j.guarded_handover room init)
  have mark := Twenty.captured_first j.gridline open₀ e.openAt e.event
  have start := seed_date (fundedStart j e room init clear)
  change a+2*j.s.high = e.u at start
  have before : a ≤ e.u := le_self_add.trans start.le
  have one : a+j.s.high ≤ e.u :=
    (add_le_add le_rfl (by rw [two_mul];exact le_self_add)).trans start.le
  have endAt := e.event.2.2.1.1.le
  have young (w : Time) (d : w ∈ Set.Icc a e.u) :=
    mark.2.1 w d.2 (start.ge.trans (add_le_add_left d.1 _))
  have first (w : Time) (d : w ∈ Set.Icc a e.u) : j.openAge e.x (j.s.Q/2) w := by
    have age : 4*(stateRow j.r j.h e.x w (j.s.Q/2)).age.val ≤ 3*j.s.Q :=
      (young _ d).2
    have long : 400000000*j.s.Q ≤ j.s.U := fresh_charge big
    have size := (stages j.s).1
    unfold openAge
    omega
  have width := (stages j.s).1
  have strip (v : Time) (lower : a+j.s.high ≤ v) (upper : v ≤ e.v)
      (cold : ∀ w ∈ Set.Ico a v, j.belowAt e.x (j.s.Q/2) w) :
      j.BodyStrip e.x a v (j.s.Q/2) :=
    j.body_warm_gate (Gap15.affordable big)
      (u:=leadIn j.s e.u) (fun y h t l r => quiet y h t l (r.trans (add_le_add_left upper _)))
      le_rfl (le_self_add.trans lower) ⟨by omega,by omega,fun t hit early =>
        (young _ ⟨hit.1,early.le.trans start.le⟩).1,cold⟩
  have high : ∃ t ∈ Set.Icc a e.v, ¬j.belowAt e.x (j.s.Q/2) t := by
    by_contra! no
    have running := strip e.v (one.trans endAt) le_rfl (fun w d => no w ⟨d.1,d.2.le⟩)
    obtain ⟨w,pos,old⟩ := intermediate j e room init clear
      (running.rows _ ⟨before.trans endAt,le_rfl⟩).cohort
    exact old (no w ⟨before.trans pos.1.le,pos.2.le⟩)
  obtain ⟨t,l,r,old,cold⟩ := j.find_high (first a ⟨le_rfl,before⟩) high
  have date : e.u ≤ t := le_of_not_gt fun h => old (first t ⟨l.le,h.le⟩).early
  have path := strip t (one.trans date) r cold
  exact ⟨t,⟨path.localize,big,lowRow.opening (young _ ⟨le_rfl,before⟩).2,one.trans date,old⟩,
    ⟨before,date⟩,path.reached (one.trans date) (first _ ⟨le_self_add,one⟩) old,r⟩

end Cycle

end
end Gacs.Paper.Frontier.WorkBand
