module

public import Estuary23.BallotPeriod

/-! The tape argument through the Process boundary, without a later high-clock premise. -/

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


namespace Pass
variable (g : Pass j o lo hi pivot r (BallotSpan j o lo hi pivot))
include g

def screenAtVote := view D.toTower j.n g.rows

variable {a : Ten.Input j.U.S} (eq : Equipped D.toTower v)
    (feedIn : Feeds j o lo hi r a)
include eq feedIn

theorem beginAtAtVote (x : ℤ) (c : Uniform.closed (Wave.n v (message D.toTower j.n a)) x) :
    g.screenAtVote 0 x = Nine.setup (Nine.bigger Uniform.device.work)
      (Nine.letters (Eval.input (machine v) (message D.toTower j.n a) (Desk.multiplier j.s)))
      (Wave.n v (message D.toTower j.n a)) x := by
  have b : x.toNat < j.s.Q := by
    have y := Wave.covers (eq.job _ a) c
    change 0 ≤ x ∧ x < (j.s.Q:ℤ) at y
    omega
  rw [screenAtVote,g.rowZero g.earlyStartAtVote eq a (g.loadedPins g.earlyStartAtVote eq feedIn) b,symbolAt,Int.toNat_of_nonneg c.1,
    coded eq.rule,Wave.n,Desk.length,priced eq.rule]
  rfl

theorem answerAtVote (i : Fin (message D.toTower j.n a).q) :
    scan D.toTower j.n (j.h (point j o (1+i.val)) g.cut) 1 =
      Nine.binaryLetter (Desk.answer (machine v) (message D.toTower j.n a) i) := by
  let z := message D.toTower j.n a
  let b := eq.job j.n a
  have width : Wave.n v z < j.s.Q := b.paid.1
  have edges : walls D.toTower j.n g.rows (Wave.n v z) := by
    intro x c e
    have k := g.beginAtAtVote eq feedIn x c
    unfold Uniform.inner at e
    rw [Nine.setup,ite_eq_right e] at k
    exact k
  obtain ⟨steps,service⟩ := g.activity width b.paid.2 (fun _ _ _ => rfl) eq.rule edges
  have trace : Uniform.Run Uniform.device (Eval.input (machine v) z (Desk.multiplier j.s))
      (Wave.n v z) g.screenAtVote := ⟨g.beginAtAtVote eq feedIn,steps⟩
  have pr := (machine v).computes Template.calls
    (Uniform.Fabric.multiplier (Desk.multiplier j.s) j.s.plan.h) z.bottom z.slots
    (Uniform.Fabric.narrow _ _ _ _ b.scalar)
  obtain ⟨schedule,cost,available⟩ := service
  have bit := trace.reads (pr.2 z.triple) (v:=g.cut)
    ⟨schedule,cost.trans g.extendTo,available⟩ i
  change g.screenAtVote g.cut (1+(i.val:ℤ)) 1 = _ at bit
  rw [screenAtVote,view,rows,date,min_eq_left (le_max_right _ _),
    show (1+(i.val:ℤ)).toNat = 1+i.val by omega] at bit
  exact bit

end Pass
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


theorem digitAtVote {a : Ten.Input j.U.S} (eq : Equipped D.toTower v)
    (b : BallotSpan j o lo hi pivot) (on : i < j.s.Q) (date : t ∈ Set.Icc lo hi)
    (before : Wave.origin j.s r + 3*Eval.unit j.s ≤ heightAt j o i t)
    (after : heightAt j o i t ≤ Wave.origin j.s r + Eval.span j.s)
    (feedIn : Feeds j o lo hi r a) (pos : Fin (Binary.width j.s.next)) :
    Caller.Field.terminal D.toTower j.n (j.h (point j o (pos.val+1)) t) =
      Binary.code ((machine v).updated (message D.toTower j.n a)) pos := by
  obtain ⟨g,hg⟩ := b.cutAt on date before after
  obtain ⟨idx,val,dig⟩ := controlDig (message D.toTower j.n a) (machine v) pos
  have e := g.answerAtVote eq feedIn idx
  rw [hg,val,←j.gridline] at e
  rw [dig] at e
  exact terminalScan _ _ _ e

end
end Gacs.Paper.Frontier.WorkBand
