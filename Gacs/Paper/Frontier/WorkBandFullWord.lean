module

public import Gacs.Paper.Frontier.WorkBandCoverage
public import Gacs.Paper.Frontier.CallerTwoTerminals
public import Gacs.Paper.Frontier.BankForecast

/-! §19.5 → §19.11. A physical terminal for each bit of the whole narrow word, including its utility. No clock alignment. The last coin is inserted by a separate gate. -/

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

theorem fits (i : Fin (Desk.stem Access.fixed j.s)) : i.val+1 < j.s.Q := by
  have fee : Desk.stem Access.fixed j.s + 1 ≤ Height.checks j.s * (54*j.s.P) :=
    a.space j.n
  have h := Height.header j.s a.scale
  have room : Height.checks j.s * (54*j.s.P) ≤ j.s.Q :=
    (Nat.mul_le_mul_right _ (Nat.le_add_right (Height.checks j.s) 8)).trans h
  omega

theorem headerBit (z : Sample) (writer : Writer) (pos : Fin z.trailer) :
    ∃ idx : Fin z.q, 1+idx.val = pos.val+1 ∧ Desk.answer writer z idx =
      Desk.header z (Desk.answer writer z) (Fin.castAdd 1 pos) := by
  have fee := narrow_room z
  exact ⟨⟨pos.val,by omega⟩,Nat.add_comm _ _,rfl⟩

include b
theorem read (i : Fin (Desk.stem Access.fixed j.s))
    (data : Feeds j o lo hi r x) (date : t ≤ hi) :
    ¬ failed a j o lo t i.val (projected a j x (Fin.castAdd 1 i)) r := by
  rintro ⟨c,d,q,v,w,wrong⟩
  have atC : c ∈ Set.Icc lo hi :=
    ⟨w.load.below.le,w.load.call.before.le.trans (w.load.bound.trans
      (w.copy.call.before.le.trans (w.copy.bound.trans date)))⟩
  have day : heightAt j o i.val c = pulseAt j.s (some r)-2 := w.load.old
  have on : i.val < j.s.Q := Nat.lt_of_succ_lt (fits a j i)
  have u := (interval j.s r b.room).2.2.2
  have v₀ : 4*Eval.unit j.s ≤ Eval.span j.s := by unfold Eval.unit;omega
  have d₀ : heightAt j o i.val c = Wave.origin j.s r + 3*Eval.unit j.s + 2 + 0 + 2*j.s.Q+1-2 := day
  obtain ⟨g,hg⟩ := b.cutAt on atC (r:=r) (by omega) (by omega)
  obtain ⟨idx,place,wrote⟩ := headerBit (message a.design.toTower j.n x)
    (machine (Live.Recover.Receiver.literal 305 128)) i
  have e := g.answer (sized a) data idx
  rw [hg,place,←j.gridline] at e
  rw [wrote] at e
  exact wrong (terminalScan _ _ _ e)

end Finish

end
end Gacs.Paper.Frontier.WorkBand
