module

public import Gacs.Paper.Frontier.WorkBandWriteBack
public import Gacs.Paper.Frontier.WorkBandReentry

/-! §19.11. Price the full interval of every physical parity pass, at every address, in real time. Two different pass windows are separated by the §20 fault width even when local clocks disagree. -/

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


namespace Finish
open Caller.Field
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)


open Live.Caller.Ballots Live.Systematic
variable {x : Ten.Input j.U.S} (b : Stretch j o lo hi pivot)

open Live.Caller.PulseIO (opening)
open Live.Parity.Pulse (fee)
open Live.Caller.Last (span)
variable {l : Fin 3}

def windowsAt (j : Stage D δ) (o : ℤ) (lo hi : Time) (l : Fin 3) : Set Time :=
  {t | t ∈ Set.Icc lo hi ∧ ∃ i < j.s.Q,
    opening j.s l ≤ heightAt j o i t ∧ heightAt j o i t ≤ opening j.s l + fee j.s}

theorem gap (s : Level) (earlier : l < r) :
    opening s l + fee s + s.Q + 32 < opening s r := by
  let v : Live.Visit := ⟨s,0,305⟩
  have step := Nat.mul_le_mul_right v.passCost (show l.val+1 ≤ r.val from earlier)
  rw [Nat.succ_mul] at step
  have a : fee s + s.Q + 32 < v.passCost := by
    change v.code + v.s.Q + 32 < v.passCost
    have large := (stages v.s).1
    unfold Live.Visit.passCost
    omega
  let t := ReadBack.afterRead v
  change Live.Caller.Last.base v + l.val*v.passCost + t + fee s + s.Q + 32 <
    Live.Caller.Last.base v + r.val*v.passCost + t
  omega

include b
theorem spaced (earlier : l < r) (left : u ∈ windowsAt j o lo hi l)
    (right : w ∈ windowsAt j o lo hi r) : u+15*j.s.high < w := by
  obtain ⟨day,i,on,_,last⟩ := left
  obtain ⟨other,k,here,first,_⟩ := right
  have limit := gap j.s earlier
  have bound : heightAt j o k u ≤ heightAt j o i u + j.s.Q :=
    pitch_distance (s:=j.s) (n:=j.s.Q) (b.strip.rows u day).2.1 on k here (by omega) (by omega)
  by_contra! near
  rcases le_total u w with order|order
  · have h := b.drift (k:=15) here day.1 order other.2 (by rw [Nat.cast_ofNat];exact near)
    omega
  have c := interval j.s r b.room
  have start := (Live.Caller.PulseIO.times j.s r).1
  have warm := b.heated here other.1 other.2
    (c.1.trans (le_self_add.trans (c.2.2.1.le.trans (start.trans first))))
  have h : heightAt j o k w ≤ heightAt j o k u :=
    b.strip.monotone here warm.le order day.2
  omega

theorem apart : Twenty.separated j.s (windowsAt j o lo hi) := by
  intro l r ne u left w right small
  have band := abs_lt.mp small
  rcases lt_or_gt_of_ne ne with h|h
  · have e := spaced a j b h left right
    rw [← NNReal.coe_lt_coe] at e
    push_cast at e
    linarith only [band,e]
  have e := spaced a j b h right left
  rw [← NNReal.coe_lt_coe] at e
  push_cast at e
  linarith only [band,e]

theorem used (l : Fin 3) : (windowsAt j o lo hi l).Nonempty := by
  have scan := surveyed a j b.strip b.time b.late b.start b.room
  have e := Caller.Field.entry a j scan (i:=0) (by have := (stages j.s).1;omega)
    (Caller.Field.times a j l).1
  refine ⟨_,e.date,0,by have := (stages j.s).1;omega,e.atAge.ge,e.atAge.le.trans le_self_add⟩

end Finish

end
end Gacs.Paper.Frontier.WorkBand
