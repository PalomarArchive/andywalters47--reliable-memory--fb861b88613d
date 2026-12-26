module

public import Wait.AllThree
public import Soundings23.Result
public import Gacs.Paper.Frontier.CurtainPitch
public import Gacs.Paper.Frontier.CurtainStand

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Soundings.Cove
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Access Live.Desk Live.Parity Template
open scoped Classical Control Template.Eval
open Stage Gap15 Seventeen.Locus Stage.Pending WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter
open WorkBand.Cycle.Shelter.Duet
noncomputable section
set_option maxRecDepth 4600
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.RecoveryWindow}
  {r k : Fin 3} {i : ℕ} {u v t : Time} {s : Six.Schedule e} {p : Duet.Any.Record e r}

open Duet.Any
/-- Exactly the five consequences from the voted-flag program needed here.
These are premises on this temporary base, never asserted of the old latch. -/
structure Paid (s : Six.Schedule e) : Prop where
  find : ∀ r, ¬risk e (s.ca r) (s.cb r) → ∃ p : Duet.Any.Record e r, fitsSix e s r p
  step : ∀ {r k}, r < k → s.cb r < s.ca k
  whereHit : ¬risk e (s.ca 0) (s.cb 1) ∨ ¬risk e (s.ca 1) (s.cb 2) ∨ risk e (s.ca 1) (s.cb 1)
  calm : ∀ {r k} {p : Duet.Any.Record e r} {q : Duet.Any.Record e k}, fitsSix e s r p →
    fitsSix e s k q → r < k → ¬risk e (s.ca r) (s.cb k) → q.vote.arg = p.vote.arg
  middle : ∀ {x : Duet.Any.Record e 0} {z : Duet.Any.Record e 2}, fitsSix e s 0 x →
    fitsSix e s 2 z → risk e (s.ca 1) (s.cb 1) → z.vote.arg = x.vote.arg
  three : ∀ {x : Duet.Any.Record e 0} {y : Duet.Any.Record e 1} {z : Duet.Any.Record e 2},
    fitsSix e s 0 x → fitsSix e s 1 y → fitsSix e s 2 z →
    (∀ r, ¬risk e (s.ca r) (s.cb r)) →
    y.vote.arg = x.vote.arg ∧ z.vote.arg = x.vote.arg

variable (f : Paid s)
include f

theorem ordered {q : Duet.Any.Record e k} (hp : fitsSix e s r p) (hq : fitsSix e s k q)
    (lt : r < k) : q.vote.arg = p.vote.arg := by
  have sub {a b c d : Time} (ac : a ≤ c) (db : d ≤ b) (h : risk e c d) : risk e a b := by
    obtain ⟨w,hit,top,low⟩ := h
    exact ⟨w,hit,top.trans (add_le_add_left db _),ac.trans low⟩
  have early := f.step (by decide : (0:Fin 3)<1)
  have late := f.step (by decide : (1:Fin 3)<2)
  have u : ¬ risk e (s.ca r) (s.cb r) := hp.2.2.2
  have v : ¬ risk e (s.ca k) (s.cb k) := hq.2.2.2
  have free (a : ¬risk e (s.ca 0) (s.cb 0)) (b : ¬risk e (s.ca 1) (s.cb 1))
      (c : ¬risk e (s.ca 2) (s.cb 2)) : ∀ i, ¬risk e (s.ca i) (s.cb i) := by
    intro i; fin_cases i <;> assumption
  have cases' : (r=0 ∧ k=1) ∨ (r=0 ∧ k=2) ∨ (r=1 ∧ k=2) := by omega
  rcases cases' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rcases f.whereHit with h|h|h
    · exact f.calm hp hq lt h
    · have d2 : ¬risk e (s.ca 2) (s.cb 2) :=
        fun bad => h (sub ((s.compute 1).order.trans late).le le_rfl bad)
      obtain ⟨z,hz⟩ := f.find _ d2
      exact (f.three hp hq hz (free u v d2)).1
    exact (v h).elim
  · by_cases mid : risk e (s.ca 1) (s.cb 1)
    · exact f.middle hp hq mid
    obtain ⟨y,hy⟩ := f.find _ mid
    exact (f.three hp hy hq (free u mid v)).2
  · rcases f.whereHit with h|h|h
    · have d0 : ¬risk e (s.ca 0) (s.cb 0) :=
        fun bad => h (sub le_rfl (early.trans (s.compute 1).order).le bad)
      obtain ⟨x,hx⟩ := f.find _ d0
      obtain ⟨l,m⟩ := f.three hx hp hq (free d0 u v)
      exact m.trans l.symm
    · exact f.calm hp hq lt h
    exact (u h).elim

theorem agreeing (hp : fitsSix e s r p) :
    ∃ m : Fin 3, ∀ l, l ≠ m → ∃ q : Duet.Any.Record e l, fitsSix e s l q ∧
      q.vote.arg = p.vote.arg := by
  obtain ⟨m,all⟩ := Duet.Any.records s
  refine ⟨m,fun l keep => ?_⟩
  by_cases eq : r=l
  · subst l;exact ⟨p,hp,rfl⟩
  obtain ⟨q,hq⟩ := all l keep
  refine ⟨q,hq,?_⟩
  rcases lt_or_gt_of_ne eq with yes|yes
  · exact ordered f hp hq yes
  exact (ordered f hq hp yes).symm

omit f in
theorem matched {ev : j.New} {r₀ : Row j ev} {init : j.startBirth} (p : Slot r₀ init)
    (pay : Paid p.s) :
    ∃ m : Fin 3, ∀ k, k ≠ m → ∃ q : Duet.Any.Record p.p k, fitsSix p.p p.s k q ∧
      q.vote.arg = p.f.vote.arg :=
  agreeing pay p.fits

#print axioms matched

end
end Gacs.Paper.Frontier.Cradle.Glass.Soundings.Cove
namespace Gacs.Paper.Frontier.Cradle.Glass.Soundings.Cove
open Stage WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open Duet.Any
theorem onFlag {g : Goal} {j : MachineStage g} {e : j.RecoveryWindow} (s : Six.Schedule e) :
    Paid s where
  find _ := record_at s
  step := step_before s
  whereHit := where_struck s
  calm := calm_arg
  middle hx hz hit := first_arg hx hz (tags_stay s hit _ _ hx hz)
  three := all_equal

theorem onFlagMatched {g : Goal} {j : MachineStage g} {e : j.New} {r₀ : Row j e}
    {init : j.startBirth} (p : Slot r₀ init) :
    ∃ m : Fin 3, ∀ k, k ≠ m → ∃ q : Duet.Any.Record p.p k, fitsSix p.p p.s k q ∧
      q.vote.arg = p.f.vote.arg :=
  matched p (onFlag _)

#print axioms onFlagMatched

end Gacs.Paper.Frontier.Cradle.Glass.Soundings.Cove
