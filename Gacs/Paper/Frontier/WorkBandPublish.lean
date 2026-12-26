module

public import Gacs.Paper.Frontier.WorkBandPorts
public import Gacs.Paper.Gap15.ClockFinishGrid

/-! §§10.16,19.5. Each change on the staggered strip comes from an
actual lower switch, with a common earlier input and unchanged centre.
The published observations therefore satisfy the delayed-call premise. -/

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

variable {width d : ℕ}
namespace Pass
variable {context : Prop} (g : Pass j o lo hi pivot r context)
include g

theorem seen (on : x.toNat < j.s.Q) (after : g.boot x.toNat ≤ d)
    (endAt : d+1 ≤ g.cut) (read : PhysicalRead j.A (point j o x.toNat) t (↑(d+1:ℕ):Time)) :
    (g.boot x.toNat:Time) ≤ t ∧ ⌊t⌋₊ ≤ d ∧
      ∀ m : ℕ, ⌊t⌋₊ ≤ m → m ≤ d → g.rows m x = j.h (point j o x.toNat) t := by
  have low : (g.boot x.toNat:Time) ≤ t := le_of_not_gt fun bad =>
    read.stable _ bad (Nat.cast_lt.mpr (by omega)) (g.launch _ on).jump
  have toStop := read.before.le.trans (Nat.cast_le.mpr endAt)
  refine ⟨low,Nat.lt_succ_iff.mp ((Nat.floor_lt zero_le).mpr read.before),?_⟩
  intro m l b
  rcases l.eq_or_lt with eq|lt
  · subst m
    exact g.shown low toStop
  have pre : t < (m:Time) := (Nat.floor_lt zero_le).mp lt
  rw [g.reads (Nat.cast_le.mp (low.trans pre.le)) (by omega)]
  exact read.held _ pre.le (Nat.cast_lt.mpr (by omega))

theorem posted (fit : width < j.s.Q) (on : x.toNat < j.s.Q) (after : g.boot x.toNat ≤ d)
    (endAt : d+1 ≤ g.cut) (read : PhysicalRead j.A (point j o x.toNat) t (↑(d+1:ℕ):Time)) :
    Call D.toTower j.n g.rows width d x ⌊t⌋₊ := by
  obtain ⟨low,h,seen⟩ := g.seen on after endAt read
  have toStop : t ≤ g.cut := read.before.le.trans (Nat.cast_le.mpr endAt)
  have old := g.shown (x:=x) low toStop
  have new := g.reads (x:=x) (after.trans (Nat.le_succ d)) endAt
  have gates := g.retained on low toStop
  have start : lo ≤ t := le_self_add.trans ((g.launch _ on).warm.le.trans low)
  refine ⟨h,fun m l b => (seen m l b).trans old.symm,?_,?_,portsAt j o x.toNat t,old.symm,?_,?_⟩
  · rw [new]
    have life : (D.cell j.n (j.h (point j o x.toNat) (↑(d+1:ℕ):Time))).2.kind = .member :=
      ((g.passage.strip.rows _ ⟨start.trans read.before.le,
        (Nat.cast_le.mpr endAt).trans g.endDate⟩).2.2 x.toNat on).2
    rw [life];decide
  · rw [old];exact gates.1
  · rw [new];exact read.called
  intro inner march
  rw [old] at march
  exact g.matched fit inner start toStop (gates.2 march)

omit g in
theorem grid (d : ℕ) : Stage.FinishSpan.adjacentDates (↑d) (↑(d+1:ℕ)) := by
  refine ⟨Nat.cast_lt.mpr (Nat.lt_succ_self _),?_⟩
  intro t h
  rw [Nat.floor_natCast]
  exact le_antisymm (Nat.lt_succ_iff.mp ((Nat.floor_lt zero_le).mpr h.2))
    ((Nat.le_floor_iff zero_le).mpr h.1)

theorem published_at (fit : width < j.s.Q) :
    published D.toTower j.n g.rows width := by
  intro d x c
  have on : x.toNat < j.s.Q := by unfold Uniform.closed at c;omega
  by_cases after : g.boot x.toNat ≤ d
  · by_cases endAt : d+1 ≤ g.cut
    · by_cases e : g.rows (d+1) x = g.rows d x
      · exact .inl e
      right
      rw [g.reads (after.trans (Nat.le_succ _)) endAt,g.reads after (by omega)] at e
      have jump := (grid d).changed (j:=j) e
      have low : lo < (↑(d+1:ℕ):Time) := le_self_add.trans_lt
        ((g.launch _ on).warm.trans_le (Nat.cast_le.mpr (by omega)))
      obtain ⟨u,p⟩ := (g.passage.run on).read_switch low
        ((Nat.cast_le.mpr endAt).trans g.endDate) jump
      exact ⟨_,g.posted fit on after endAt p⟩
    left
    rw [rows,rows,date,date,min_eq_left (by omega),min_eq_left (by omega)]
  left
  rw [rows,rows,date,date,max_eq_left (by omega),max_eq_left (by omega)]

end Pass
end
end Gacs.Paper.Frontier.WorkBand
