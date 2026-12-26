module

public import Gacs.Paper.Frontier.BankApplied

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Banks.Patch
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Stage Stage.Ballot
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3900
set_option maxHeartbeats 1350000

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {lo hi t v q : Time}
    {i k pivot α β : ℕ} {r : Fin 3}
open Loading.Serving Pulse Pulse.BusRun
open scoped Control
variable {d e n u z l : ℕ}
open Parity.Height Cycle.Deposit

/-- A single protected interval. It may start well into Compute or
Process and need only reach the last requested age β. -/
structure Zone {D : Design} {δ : ℝ} (j : Stage D δ) (o : ℤ) (lo hi : Time)
    (pivot α β : ℕ) : Prop extends Deck j o lo hi pivot α where
  last : ∀ i < j.s.Q, β < heightAt j o i hi

variable (b : Zone j o lo hi pivot α β)
open Caller.Field (moment Arrived)
include b

theorem ticks : Bounded j o lo hi (moment a j o lo hi) α β := by
  constructor
  intro i on d l r
  have low : heightAt j o i lo < d-1 := by have := b.small on; omega
  have high := b.last i on
  have life := Ballot.column b.strip on b.time
  obtain ⟨q,u,left,right,call,pre,post,_⟩ := sourceAt life
    (Ballot.notCut b.strip on b.time) (d-1) 0 (fun _ => ()) (fun _ => ()) (by
      intro grid n lt change
      obtain ⟨w,act,prior⟩ := PairGrid.active (A:=j.A) grid life lt change
      exact ⟨w,act,prior,fun _ => (ite_self _).symm⟩) low (by change d - 1 < heightAt j o i hi; omega)
  have h : ∃ t, Arrived a j o lo hi i d t :=
    ⟨u,⟨(left.trans call.before).le,right⟩,post.trans (by omega),q,left,call,
       (congrArg Nat.succ pre).trans (by omega)⟩
  simp only [Caller.Field.moment,dite_eq_left h]
  exact ⟨h.choose_spec.date,h.choose_spec.atAge,h.choose_spec.rose⟩

theorem keptUntil {d e : ℕ} (on : i < j.s.Q) (ok : own k)
    (first : α ≤ d) (last : e ≤ β) (order : d ≤ e)
    (quiet : Loading.Serving.fixed j o lo hi i d e (Loading.Serving.pin j k)) :
    row a j o lo hi e i k = row a j o lo hi d i k := by
  rw [rowOn a j ok,rowOn a j ok]
  exact unaltered b.toDeck (ticks a j b) on first last order quiet

theorem riseAt {d : ℕ} (on : i < j.s.Q) (ok : own k)
    (first : α ≤ d+1) (last : d+1 ≤ β) :
    ∃ q v, lo < q ∧ v ≤ hi ∧ PhysicalRead j.A (point j o i) q v ∧
      heightAt j o i q = d ∧ row a j o lo hi (d+1) i k = plane j o v i k := by
  obtain ⟨date,_,q,low,act,old⟩ := (ticks a j b).cut i on _ first last
  exact ⟨q,_,low,date.2,act,Nat.succ.inj old,rowOn a j ok⟩

/-- Read an invariant at any actual instant in an age band. -/
theorem fromWindow {d e : ℕ} (on : i < j.s.Q) (ok : own k)
    (first : α ≤ d) (last : e ≤ β)
    (quiet : Loading.Serving.fixed j o lo hi i d e (Loading.Serving.pin j k))
    (day : t ∈ Set.Icc lo hi)
    (low : d ≤ heightAt j o i t) (high : heightAt j o i t < e) :
    plane j o t i k = row a j o lo hi d i k := by
  let obs := ticks a j b
  have ix := obs.cut i on e (by omega) last
  have start := beforeAt b.toDeck obs on first (by omega) day low
  have stop : t ≤ moment a j o lo hi i e := by
    by_contra! past
    have hot := b.heated on ix.1.1 ix.1.2 (first.trans ((low.trans high.le).trans_eq ix.2.1.symm))
    exact high.not_ge (ix.2.1.symm.le.trans (b.strip.monotone on hot.le past.le day.2))
  rw [rowOn a j ok]
  exact unchanged b.toDeck obs on first last quiet start stop (by omega)

end
end Gacs.Paper.Frontier.WorkBand.Banks.Patch
