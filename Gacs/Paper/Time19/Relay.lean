module

public import Gacs.Paper.Time19.RelayRow

/-! The majority register contributes zero at the Rand position, so the actual XOR in Finish reads exactly the address-zero bit. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Fifteen Gacs.Paper.Uniform
open Frontier.Caller Frontier.Caller.Field Stage WorkBand
open Live Live.Systematic Live.Parity Live.Caller.Last Live.Caller.Ballots
open scoped Classical Template.Eval Control
noncomputable section

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {lo hi t v : Time} {pivot i k : ℕ}


variable (b : Stretch j o lo hi pivot) {bit : Bool}

variable (first : Basis a j o lo hi bit)
include b first

theorem postedAt (ell : Option (Fin 3)) (dt : t ∈ Set.Icc lo hi)
    (pre : clockAt a j o (Desk.stem Access.fixed j.s) t + 1 = j.s.process) :
    Frontier.Caller.Field.ballot a j ell (atPitch a j o t (Desk.stem Access.fixed j.s)) = voteValue bit ell := by
  let i := Desk.stem Access.fixed j.s
  have on : i < j.s.Q := space a j
  have ray := surveyed a j b.strip b.time b.late b.start b.room
  obtain ⟨_,_,_,_⟩ := Live.Caller.Ballots.times ell (charge a j)
  change clockAt a j o i t + 1 = j.s.process at pre
  obtain ⟨q,v,copy,e⟩ := sampledAt a j ray on b.start b.room dt _ _
    (show j.s.compute ≤ pulseAt j.s ell by omega) (by omega)
    (posted a j ray on ell dt (by omega))
  have qd : q ∈ Set.Icc lo hi := ⟨copy.below.le,copy.call.before.le.trans (copy.bound.trans dt.2)⟩
  have qa : clockAt a j o i q = pulseAt j.s ell := copy.old
  obtain ⟨_,_,_,val⟩ := sampledAt a j ray on b.start b.room qd _ _
    (show j.s.compute ≤ pulseAt j.s ell-2 by omega) (by omega)
    (foundation a j b first ell qd qa)
  exact (val.trans e).symm

theorem carriedBit : Finish.toss a j o lo hi = bit := by
  let i := Desk.stem Access.fixed j.s
  have on : i < j.s.Q := space a j
  have ray := surveyed a j b.strip b.time b.late b.start b.room
  have top := Frontier.Caller.Field.entry a j ray on (Frontier.Caller.Field.starts a j)
  obtain ⟨t,early,call,last⟩ := top.rose
  have dt : t ∈ Set.Icc lo hi := ⟨early.le,call.before.le.trans top.date.2⟩
  have view := aperture a j ray on early top.date.2 call
  obtain ⟨aux,adv,e⟩ := view.effect
  let z := sampleAt a j o i t
  have h : z.center.head.age + 1 = j.s.process := (congrArg Nat.succ view.day).trans last
  have vote := Live.Caller.Ballots.elected (charge a j) z aux adv (same:=false) view.member h
  have idle := Live.Caller.Ballots.closing (charge a j) aux view.member h
  let y := atPitch a j o t i
  have base : pin a j 110 y = bit := postedAt a j b first none dt last
  have d₀ : pin a j 10 y = false := postedAt a j b first (some 0) dt last
  have d₁ : pin a j 12 y = false := postedAt a j b first (some 1) dt last
  have d₂ : pin a j 14 y = false := postedAt a j b first (some 2) dt last
  let p := Frontier.Caller.Field.point a j o lo hi i j.s.process
  have r : pin a j 110 p = bit := by
    have c := Live.Caller.Last.call ⟨.guarded,305,aux⟩ j.s z false adv
      (Live.Caller.Last.early _ z (by omega)) (k:=110) (by decide) (by decide) Local.keep (by rw [idle];exact ⟨rfl,rfl⟩)
    change _ = z.center.old.narrow 110 at c
    rw [show z.center.old = _ from view.old] at c
    exact ((e 110 (by decide)).trans c).trans base
  rw [show z.center.old = _ from view.old] at vote
  have det : pin a j 8 p = Live.majority (pin a j 10 y) (pin a j 12 y) (pin a j 14 y) :=
    (e 8 (by decide)).trans vote
  change (pin a j 8 p ^^ pin a j 110 p) = bit
  rw [r,det,d₀,d₁,d₂]
  cases bit <;> rfl

omit b first in
theorem broadcast : Relay :=
  fun g j _ _ _ _ _ span initial => carriedBit (Ribbon.receiver305 g) j span initial

omit b first in
theorem fromSwitches : FromSwitches := by
  intro actual g j e h init clear period
  obtain ⟨i,k,t,pre,pair,live,kept⟩ := actual g j e h init clear period
  exact ⟨i,k,t,pre,pair,live,broadcast g j _ _ _ _ _ period.strip kept⟩

end
end Gacs.Paper.Frontier.Time19
