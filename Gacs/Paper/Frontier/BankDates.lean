module

public import Gacs.Paper.Frontier.BankGoal
public import Gacs.Paper.Frontier.RecoverSnap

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

open Loading.Serving
open Caller.Field (moment Arrived)
open Pulse
variable (b : Stretch j o lo hi pivot)
include b

/-- Same physical dates as Finish.toss. Unlike the old Compute-only
observer they run through both the encoder and the protected copies. -/
theorem dates : Bounded j o lo hi (moment a j o lo hi) j.s.compute (Crossing.tallyAt j.s) := by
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

def row (o : ℤ) (lo hi : Time) (d : ℕ) := snap j o (moment a j o lo hi) d

omit b in
theorem rowOn {d : ℕ} (ok : own k) :
    row a j o lo hi d i k = plane j o (moment a j o lo hi i d) i k := by
  rw [row,Loading.Serving.snap,ite_eq_left ok]

theorem retained {d e : ℕ} (on : i < j.s.Q) (ok : own k)
    (first : j.s.compute ≤ d) (last : e ≤ Crossing.tallyAt j.s) (order : d ≤ e)
    (quiet : Loading.Serving.fixed j o lo hi i d e (Loading.Serving.pin j k)) :
    row a j o lo hi e i k = row a j o lo hi d i k := by
  rw [rowOn a j ok,rowOn a j ok]
  exact unaltered (fullDeck b) (dates a j b) on first last order quiet

theorem justAfter {d : ℕ} (on : i < j.s.Q) (ok : own k)
    (first : j.s.compute ≤ d+1) (last : d+1 ≤ Crossing.tallyAt j.s) :
    ∃ q v, lo < q ∧ v ≤ hi ∧ PhysicalRead j.A (point j o i) q v ∧
      heightAt j o i q = d ∧ row a j o lo hi (d+1) i k = plane j o v i k := by
  obtain ⟨date,_,q,low,act,old⟩ := (dates a j b).cut i on _ first last
  exact ⟨q,_,low,date.2,act,Nat.succ.inj old,rowOn a j ok⟩

/-- Read an invariant at any actual instant in an age band. -/
theorem within {d e : ℕ} (on : i < j.s.Q) (ok : own k)
    (first : j.s.compute ≤ d) (last : e ≤ Crossing.tallyAt j.s)
    (quiet : Loading.Serving.fixed j o lo hi i d e (Loading.Serving.pin j k))
    (day : t ∈ Set.Icc lo hi)
    (low : d ≤ heightAt j o i t) (high : heightAt j o i t < e) :
    plane j o t i k = row a j o lo hi d i k := by
  let obs := dates a j b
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
