module

public import Gacs.Paper.Frontier.BankRanges

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Banks
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Stage Stage.Ballot
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3800
set_option maxHeartbeats 1100000

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {lo hi t v q : Time}
    {i k pivot : ℕ} {r : Fin 3}

open Loading.Serving Pulse Pulse.BusRun
open scoped Control
variable (b : Stretch j o lo hi pivot)
variable {d e n u z l : ℕ}
open Parity.Height Cycle.Deposit

open Live.Protection
variable {s : Level} {x : Ten.Input j.U.S}

open Caller.Field (moment Arrived)
include b
theorem extendedDates : Bounded j o lo hi (moment a j o lo hi) j.s.compute (Crossing.tallyAt j.s+1) := by
  constructor
  intro i on d left right
  have early : heightAt j o i lo < d-1 := by
    have := b.small on
    have m := compute j.s b.room
    have h := stages j.s
    omega
  have late : d - 1 < heightAt j o i hi := by
    have := Crossing.funded a j
    unfold Crossing.doneAt at this
    have := Crossing.finishAge b on
    have := Crossing.relative j.s
    have := (stages j.s).1
    omega
  obtain ⟨q,u,l,r,call,pre,post,_⟩ := sourceAt (b.run on)
    (Ballot.notCut b.strip on b.time) (d-1) 0 (fun _ => ()) (fun _ => ()) (by
      intro grid n lt change
      obtain ⟨w,act,prior⟩ := PairGrid.active (A:=j.A) grid (b.run on) lt change
      exact ⟨w,act,prior,fun _ => (ite_self _).symm⟩) early late
  have h : ∃ t, Arrived a j o lo hi i d t :=
    ⟨u,⟨(l.trans call.before).le,r⟩,post.trans (by omega),q,l,call,
       (congrArg Nat.succ pre).trans (by omega)⟩
  simp only [Caller.Field.moment,dite_eq_left h]
  exact ⟨h.choose_spec.date,h.choose_spec.atAge,h.choose_spec.rose⟩

theorem underTally {d e : ℕ} (on : i < j.s.Q) (ok : own k)
    (first : j.s.compute ≤ d) (last : e ≤ Crossing.tallyAt j.s+1)
    (quiet : Loading.Serving.fixed j o lo hi i d e (Loading.Serving.pin j k))
    (day : t ∈ Set.Icc lo hi)
    (low : d ≤ heightAt j o i t) (high : heightAt j o i t < e) :
    plane j o t i k = row a j o lo hi d i k := by
  let obs := extendedDates a j b
  have ix := obs.cut i on e (by omega) last
  have start := beforeAt (fullDeck b) obs on first (by omega) day low
  have stop : t ≤ moment a j o lo hi i e := by
    by_contra! past
    have hot := b.heated on ix.1.1 ix.1.2 (first.trans ((low.trans high.le).trans_eq ix.2.1.symm))
    exact high.not_ge (ix.2.1.symm.le.trans (b.strip.monotone on hot.le past.le day.2))
  rw [rowOn a j ok]
  exact unchanged (fullDeck b) obs on first last quiet start stop (by omega)

end
end Gacs.Paper.Frontier.WorkBand.Banks
