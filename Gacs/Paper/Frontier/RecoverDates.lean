module

public import Gacs.Paper.Frontier.BankClock
public import Gacs.Paper.Frontier.RecoverPending

/-! §§13.3, 19.1. Actual per-pitch crossing dates on a clear strip. Dates can be supplied by the common period observer. Existence needs neither a shared clock nor an assumed successful application. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading.Serving
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Live.Recover
open scoped Classical Template.Eval
noncomputable section
open Fourteen Fifteen Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

structure Bounded (j : Stage D δ) (o : ℤ) (lo hi : Time) (c : ℕ → ℕ → Time) (α β : ℕ) : Prop where
  cut : ∀ i < j.s.Q, ∀ d, α ≤ d → d ≤ β →
    c i d ∈ Set.Icc lo hi ∧ heightAt j o i (c i d) = d ∧
    ∃ q, lo < q ∧ PhysicalRead j.A (point j o i) q (c i d) ∧ heightAt j o i q + 1 = d

abbrev Dates (j : Stage D δ) (o : ℤ) (lo hi : Time) (c : ℕ → ℕ → Time) :=
  Bounded j o lo hi c j.s.compute j.s.process

/-- The only part of the surrounding period that a local decoder needs.
The lower age can be the beginning of a later intact round. -/
structure Deck (j : Stage D δ) (o : ℤ) (lo hi : Time) (pivot α : ℕ) : Prop where
  strip : j.RimStrip o lo hi pivot
  room : 400000000 ≤ j.s.plan.R
  time : lo + j.s.high ≤ hi
  small : ∀ {i}, i < j.s.Q → heightAt j o i lo + 7000 < α
  heated : ∀ {i t}, i < j.s.Q → lo ≤ t → t ≤ hi →
    α ≤ heightAt j o i t → EarlyStrip.margin j lo < t

theorem fullDeck (b : Stretch j o lo hi pivot) : Deck j o lo hi pivot j.s.compute := by
  refine ⟨b.strip,b.room,b.time,?_,fun {_ _} => b.heated⟩
  intro i on
  have x := b.small on
  have y := compute j.s b.room
  have := (stages j.s).1
  omega

def plane (j : Stage D δ) (o : ℤ) (t : Time) : Plane :=
  fun i => (Post.memory j o i t).narrow

def snap (j : Stage D δ) (o : ℤ) (c : ℕ → ℕ → Time) (d : ℕ) : Plane :=
  fun i k => if Pulse.own k then plane j o (c i d) i k else false

def trace (j : Stage D δ) (o : ℤ) (c : ℕ → ℕ → Time) (base : ℕ) : Parity.Trace :=
  fun z => snap j o c (base+3*z)

variable {d y : ℕ} {c : ℕ → ℕ → Time}
section
variable (b : Stretch j o lo hi pivot)
include b

theorem actualDates : ∃ c, Dates j o lo hi c := by
  let P := fun i d t => t ∈ Set.Icc lo hi ∧ heightAt j o i t = d ∧
    ∃ q, lo < q ∧ PhysicalRead j.A (point j o i) q t ∧ heightAt j o i q + 1 = d
  refine ⟨fun i d => if h : ∃ t, P i d t then h.choose else lo, ⟨?_⟩⟩
  intro i on d left right
  have low : heightAt j o i lo < d-1 := by
    have := b.small on
    have := compute j.s b.room
    omega
  have high := Ballot.above b.strip on b.room b.late b.time
  let x := point j o i
  have life : MemberRun j.A x lo hi := b.run on
  obtain ⟨q,v,l,r,call,pre,post,_⟩ := sourceAt life
    (Ballot.notCut b.strip on b.time) (d-1) 0 (fun _ => ()) (fun _ => ()) (by
      intro g i l change
      obtain ⟨w,act,eq⟩ := PairGrid.active (A:=j.A) g life l change
      exact ⟨w,act,eq,fun _ => (ite_self _).symm⟩) low ((Nat.sub_le d _).trans_lt (right.trans_lt high))
  have h : ∃ t, P i d t :=
    ⟨v,⟨(l.trans call.before).le,r⟩,post.trans (by omega),q,l,call,
      (congrArg Nat.succ pre).trans (by omega)⟩
  rw [dite_eq_left h]
  exact h.choose_spec

end
variable {lowAge highAge : ℕ} (b : Deck j o lo hi pivot lowAge)
include b
variable (dates : Bounded j o lo hi c lowAge highAge) (on : i < j.s.Q)
include dates on

theorem beforeAt (left : lowAge ≤ d) (right : d ≤ highAge)
    (dt : t ∈ Set.Icc lo hi) (h : d ≤ heightAt j o i t) : c i d ≤ t := by
  by_contra! earlier
  obtain ⟨date,_,q,_,rose,old⟩ := dates.cut i on d left right
  by_cases x : t ≤ q
  · have warm := b.heated on dt.1 dt.2 (left.trans h)
    have up : heightAt j o i t ≤ heightAt j o i q :=
      b.strip.monotone on warm.le x (rose.before.le.trans date.2)
    omega
  have same : heightAt j o i t = heightAt j o i q :=
    congrArg (fun z => (j.A.F z).age.val) (rose.held t (le_of_not_ge x) earlier)
  omega

theorem ordered (left : lowAge ≤ d) (right : y ≤ highAge) (order : d ≤ y) :
    c i d ≤ c i y := by
  obtain ⟨date,h,_⟩ := dates.cut i on y (left.trans order) right
  exact beforeAt b dates on left (order.trans right) date (order.trans_eq h.symm)

end
end Gacs.Paper.Frontier.WorkBand.Loading.Serving
