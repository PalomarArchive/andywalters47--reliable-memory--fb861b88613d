module

public import Gacs.Paper.Frontier.CallerProvenance

/-! §19.7 → §19.11. At any prefix pitch, the bit entering the Process encoder is exactly the majority of the three previously stored deterministic results. We derive zero random overlay here from its own earlier crossing. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Live.Parity
open Live.Caller (outcome)
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
open Stage.Ballot (ageAt sourceAt)
open Fifteen
variable {x : ℤ} {u b t w z : Time}
open Stage
open Live.Caller.Last (slot firing valid provides)
variable {o : ℤ} {i : ℕ} {l : Fin 3} {bit : Bool}
namespace Field
variable {start finish : ℕ} {q v d r : Time}
variable (ray : Survey a j o u b m)
open Live.Caller.PulseIO (opening ops)
open Live.Parity.Pulse
variable {f : ℕ → Orders} {k : ℕ}
open Live.Caller.PulseIO (phase)
open Live.Caller.Last (row hasSlot)
variable {z₀ : ℕ}
variable (awake : ¬wipe a j o u b)
variable (on : i < j.s.Q)

open Live.Caller.Panel
open Live.Systematic
open Live.Caller.Ballots
variable {ell : Option (Fin 3)} {w₀ : ℕ}
variable (low : openingAge j.r j.h o u) (room : 400000000 ≤ j.s.plan.R)
variable (inside : i < Desk.stem Access.fixed j.s) (pos : i + 1 < j.s.Q)

structure PanelRead (o : ℤ) (i : ℕ) (u b t : Time) : Prop where
  date : t ∈ Set.Icc u b
  prior : clockAt a j o i t + 1 = j.s.process
  crossed : PhysicalRead j.A (Nineteen.place j.s o i) t (moment a j o u b i j.s.process)
  majority : captured a j o u b i = elect (passes a j (atPitch a j o t i) false)

include ray on low room inside pos

theorem picked : ∃ t, PanelRead a j o i u b t := by
  have top := entry a j ray on (starts a j)
  obtain ⟨t,first,call,last⟩ := top.rose
  have date : t ∈ Set.Icc u b := ⟨first.le,call.before.le.trans top.date.2⟩
  have view := aperture a j ray on first top.date.2 call
  obtain ⟨aux,adv,eq⟩ := view.effect
  let z := sampleAt a j o i t
  have h : z.center.head.age + 1 = j.s.process := (congrArg Nat.succ view.day).trans last
  have elected := Live.Caller.Ballots.elected (charge a j) z aux adv (same:=false) view.member h
  have lastCall := Live.Caller.Ballots.closing (charge a j) aux view.member h
  have zero := randomZero a j ray on low room inside pos date last
  have r : pin a j 110 (point a j o u b i j.s.process) = false := by
    have stored := Live.Caller.Last.call ⟨.guarded,305,aux⟩ j.s z false adv
      (Live.Caller.Last.early _ z (by omega)) (k:=110) (by decide) (by decide) Live.Caller.Last.Local.keep (by
        rw [show Live.Caller.selected _ _ z = _ from lastCall]
        exact ⟨rfl,rfl⟩)
    change _ = z.center.old.narrow 110 at stored
    rw [show z.center.old = _ from view.old] at stored
    exact ((eq 110 (by decide)).trans stored).trans zero
  rw [show z.center.old = _ from view.old] at elected
  refine ⟨t,date,last,call,?_⟩
  change (pin a j 8 (point a j o u b i j.s.process) ^^
    pin a j 110 (point a j o u b i j.s.process)) = _
  rw [r,Bool.xor_false]
  exact (eq 8 (by decide)).trans elected

end Field

end
end Gacs.Paper.Frontier.Caller

