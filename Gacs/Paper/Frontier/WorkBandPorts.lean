module

public import Gacs.Paper.Frontier.WorkBandLater

/-! §§10.16, 19.5. Sample each column from its own reset switch
to the common cut. Both input letters of a marching interior call
are the real full lower letters of the sampled row at its read date. -/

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


abbrev portsAt (j : Stage D δ) (o : ℤ) (i : ℕ) (t : Time) :=
  Gap15.Fields.nearby (A:=j.A) (point j o i) t

namespace Pass
variable {context : Prop} (g : Pass j o lo hi pivot r context)
include g

def date (x : ℤ) (t : ℕ) := min g.cut (max (g.boot x.toNat) t)

def rows : Rows ℤ j.L.S :=
  fun t x => j.h (point j o x.toNat) (g.date x t)

theorem reads {d : ℕ} (after : g.boot x.toNat ≤ d) (stop : d ≤ g.cut) :
    g.rows d x = j.h (point j o x.toNat) d := by
  rw [rows,date,max_eq_right after,min_eq_right stop]

theorem shown (early : (g.boot x.toNat:Time) ≤ t) (endAt : t ≤ g.cut) :
    g.rows ⌊t⌋₊ x = j.h (point j o x.toNat) t := by
  rw [g.reads ((Nat.le_floor_iff zero_le).mpr early)
    (Nat.cast_le.mp ((Nat.floor_le zero_le).trans endAt)),←j.gridline]

theorem port {side : Bool} (on : i < j.s.Q) (body : k < j.s.Q)
    (time : t ∈ Set.Icc lo hi)
    (place : Gap15.near j.A (point j o i) side = point j o k) :
    (portsAt j o i t).side side = j.h (point j o k) t ∧
      (j.cell ((portsAt j o i t).side side)).2.kind.live := by
  have row := g.passage.strip.rows t time
  have l : member j.A (point j o i) t := (row.2.2 i on).2
  have n : member j.A (Gap15.near j.A (point j o i) side) t := by
    rw [place]; exact (row.2.2 k body).2
  have q := (show (portsAt j o i t).side side = j.h (Gap15.near j.A (point j o i) side) t from j.raw_at l n (g.passage.strip.safe _ on _ time))
  rw [place] at q
  refine ⟨q,?_⟩
  rw [q]
  exact row.1.1.1 k body

theorem matched {width : ℕ} (fit : width < j.s.Q) (atX : Uniform.inner width x)
    (start : lo ≤ t) (endAt : t ≤ g.cut)
    (active : resetAge j.s r + 1 < heightAt j o x.toNat t) :
    matchesAt D.toTower j.n g.rows (portsAt j o x.toNat t) x ⌊t⌋₊ := by
  obtain ⟨left,right⟩ := atX
  have on : x.toNat < j.s.Q := by omega
  have m : (x-1).toNat < j.s.Q := by omega
  have n : (x+1).toNat < j.s.Q := by omega
  have toHi := endAt.trans g.endDate
  have l := g.neighbor on m (by omega) (by omega) start toHi active
  have u := g.neighbor on n (by omega) (by omega) start toHi active
  have a : Gap15.near j.A (point j o x.toNat) false = point j o (x-1).toNat := by
    rw [show x.toNat = (x-1).toNat+1 by omega]
    exact (j.pitch_next o _).2
  have b : Gap15.near j.A (point j o x.toNat) true = point j o (x+1).toNat := by
    rw [show (x+1).toNat = x.toNat+1 by omega]
    exact (j.pitch_next o _).1
  obtain ⟨le,lv⟩ := g.port on m ⟨start,toHi⟩ a
  obtain ⟨re,rv⟩ := g.port on n ⟨start,toHi⟩ b
  exact ⟨fun d => by cases d; exact lv; exact rv,
    le.trans (g.shown l endAt).symm,re.trans (g.shown u endAt).symm⟩

end Pass
end
end Gacs.Paper.Frontier.WorkBand
