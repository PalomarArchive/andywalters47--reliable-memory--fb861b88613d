module

public import Gacs.Paper.Frontier.WorkBandLater

/-! §19.5. A processor read may occur at an arbitrary real time of
the output window. Select its own closing date in the sampled history.
All available service lies in its past. -/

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


namespace Stretch
variable (b : Stretch j o lo hi pivot)
include b

theorem cutAt (on : i < j.s.Q) (date : t ∈ Set.Icc lo hi)
    (before : Wave.origin j.s r + 3*Eval.unit j.s ≤ heightAt j o i t)
    (after : heightAt j o i t ≤ Wave.origin j.s r + Eval.span j.s) :
    ∃ g : Pass j o lo hi pivot r, g.cut = ⌊t⌋₊ := by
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

end Stretch
end
end Gacs.Paper.Frontier.WorkBand
