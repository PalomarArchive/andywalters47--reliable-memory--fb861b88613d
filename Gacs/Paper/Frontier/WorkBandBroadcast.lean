module

public import Gacs.Paper.Frontier.WorkBandSpread

/-! §19.6. For a clean body strip, the terminal value reaches
every cell before its own closing read, whether or not other cells
have already finished capture. The induction charges two age units
per inward hop and never follows a vote through a future call. -/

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

namespace Ballots
variable {l : Eval.Lane}
variable (b : Stretch j o lo hi pivot) (eq : Equipped D.toTower v)
  (on : i < j.s.Q) (inRange : Eval.target j.s l < j.s.Q)
variable {z : Ten.Input j.U.S} (data : Feeds j o lo hi r z)
include b eq data

theorem terminal (space : Binary.width j.s.next ≤ j.s.Q)
    (inside : t ∈ Set.Icc lo hi)
    (low : beginAge j.s r ≤ heightAt j o (Eval.target j.s l) t)
    (high : heightAt j o (Eval.target j.s l) t < endAge j.s r)
    (here : Eval.target j.s l < j.s.Q) :
    Caller.Field.terminal D.toTower j.n (j.h (point j o (Eval.target j.s l)) t) =
      Eval.expected ((machine v).updated (message D.toTower j.n z)) l := by
  obtain ⟨h,n⟩ := Eval.labelled ((machine v).updated (message D.toTower j.n z)) l
  have c := digit eq b here inside (le_trans (Nat.le_add_right _ 2) low) high.le data ⟨_,h⟩
  rw [Eval.exact_place space, Nat.add_comm 1]
  exact c.trans n

include inRange on

theorem broadcast (space : Binary.width j.s.next ≤ j.s.Q)
    (date : t ∈ Set.Icc lo hi)
    (high : beginAge j.s r + 2*hops i (Eval.target j.s l) < heightAt j o i t) :
    bit j o i r l t = Eval.expected ((machine v).updated (message D.toTower j.n z)) l := by
  generalize dist : hops i (Eval.target j.s l) = d at high
  induction d using Nat.strong_induction_on generalizing i t with
  | ind d ih =>
    obtain ⟨u,inside,age,stop,load⟩ := source b eq on inRange date (dist.symm ▸ high)
    rw [load]
    unfold Ballots.input Ballots.copy
    have loc : position D.toTower j.n (portsAt j o i u).center = (i:ℤ) :=
      (b.identified on inside).2
    rw [loc]
    change (if (i:ℤ) = (Eval.target j.s l:ℤ) then _ else _) = _
    by_cases hit : i = Eval.target j.s l
    · rw [ite_eq_left (by omega)]
      subst i
      exact terminal b eq data space inside (by omega) stop on
    obtain ⟨next,lower,upper,one⟩ := closer hit on inRange
    rw [ite_eq_right (by omega)]
    have move : (portsAt j o i u).side (heading D.toTower j.n (portsAt j o i u).center l) =
        j.h (point j o (nextPitch i (Eval.target j.s l))) u := toward b on inRange inside hit
    rw [move]
    have last : heightAt j o i u ≤ heightAt j o (nextPitch i (Eval.target j.s l)) u+1 :=
      pitch_distance (s:=j.s) (n:=1) (b.strip.rows u inside).2.1 next i on upper lower
    exact ih (hops (nextPitch i (Eval.target j.s l)) (Eval.target j.s l)) (by omega)
      next inside rfl (by omega)

end Ballots
end
end Gacs.Paper.Frontier.WorkBand
