module

public import Estuary23.PrefixUse23

/-! The period argument through the Process boundary, without a later high-clock premise. -/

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
theorem BallotSpan.passage (b : BallotSpan j o lo hi pivot) (r : Fin 3) : Passage j o lo hi pivot r :=
  ⟨b.strip,b.room,b.time,fun {i} on => by
    have a := b.small on
    have h := (interval j.s r b.room).1
    have c := compute j.s b.room
    have size := (stages j.s).1
    omega⟩

def BallotSpan.period (b : BallotSpan j o lo hi pivot) (r : Fin 3) :
    Pass j o lo hi pivot r (BallotSpan j o lo hi pivot) := by
  have h := interval j.s r b.room
  have first := fun i (on : i < j.s.Q) => b.locate on h.1 (le_self_add.trans h.2.2.1.le)
  let boot := fun i => if e : i < j.s.Q then (first i e).choose else 0
  have later := b.locate (i:=0) (k:=resetAge j.s r + 16*j.s.Q) (by have := (stages j.s).1;omega)
    (h.1.trans le_self_add) (by omega)
  exact ⟨b,b.passage r,boot,later.choose,fun i on => by
    dsimp only [boot]
    rw [dite_eq_left on]
    exact (first i on).choose_spec,later.choose_spec,later.choose,le_rfl,
    later.choose_spec.ends,by
      rw [later.choose_spec.post]
      have := (stages j.s).1
      omega⟩

end
end Gacs.Paper.Frontier.WorkBand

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


open Gap15
theorem Pass.earlyStartAtVote (g : Pass j o lo hi pivot r (BallotSpan j o lo hi pivot)) : launchRoom j o lo r := by
  intro i on
  have small := g.span.small on
  have cost := compute j.s g.span.room
  have origin : j.s.compute ≤ Wave.origin j.s r := Nat.le_add_right _ _
  have := (stages j.s).1
  unfold threshold
  omega

theorem BallotSpan.identified (b : BallotSpan j o lo hi pivot) (on : i < j.s.Q) (inside : t ∈ Set.Icc lo hi) :
    registeredAt D.toTower j.n i (j.h (point j o i) t) :=
  (b.passage 0).identified on inside

end
end Gacs.Paper.Frontier.WorkBand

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


namespace BallotSpan
variable (b : BallotSpan j o lo hi pivot)
include b
theorem previous (on : i < j.s.Q) (start : lo ≤ t) (last : t ≤ hi)
    (high : j.s.compute ≤ heightAt j o i t) :
    ∃ u, lo ≤ u ∧ u ≤ t ∧ Gap15.producedAt j.A (point j o i) u t ∧
      heightAt j o i t ≤ heightAt j o i u + 1 := by
  have small := b.small on
  have h := compute j.s b.room
  have := (stages j.s).1
  exact (b.passage 0).previous on start last (by omega)
end BallotSpan

end
end Gacs.Paper.Frontier.WorkBand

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


namespace BallotSpan
variable (b : BallotSpan j o lo hi pivot)
include b

theorem cutAt (on : i < j.s.Q) (date : t ∈ Set.Icc lo hi)
    (before : Wave.origin j.s r + 3*Eval.unit j.s ≤ heightAt j o i t)
    (after : heightAt j o i t ≤ Wave.origin j.s r + Eval.span j.s) :
    ∃ g : Pass j o lo hi pivot r (BallotSpan j o lo hi pivot), g.cut = ⌊t⌋₊ := by
  let p := b.period r
  have paid : (p.stop : Time) ≤ t := by
    by_contra! h
    have c := (interval j.s r b.room).2.2.2
    have k : j.s.compute ≤ Wave.origin j.s r := Nat.le_add_right _ _
    have warm := b.heated on date.1 date.2 (by omega)
    have order : heightAt j o i t ≤ heightAt j o i p.stop :=
      b.strip.monotone on warm.le h.le p.done.ends
    have lim := (p.range on).2
    unfold resetAge at lim
    omega
  have dist : heightAt j o 0 t ≤ heightAt j o i t+j.s.Q :=
    pitch_distance (s:=j.s) (n:=j.s.Q) (b.strip.rows _ date).2.1
      on 0 (Nat.zero_lt_of_lt on) (by omega) (by omega)
  have bound : heightAt j o 0 ⌊t⌋₊ ≤ Wave.origin j.s r + Eval.span j.s + j.s.Q := by
    unfold heightAt Ballot.ageAt
    rw [←j.gridline]
    exact dist.trans (Nat.add_le_add_right after _)
  exact ⟨{ p with cut := ⌊t⌋₊, extendTo := (Nat.le_floor_iff zero_le).mpr paid, endDate := (Nat.floor_le zero_le).trans date.2, maxAge := bound },rfl⟩

end BallotSpan
end
end Gacs.Paper.Frontier.WorkBand
