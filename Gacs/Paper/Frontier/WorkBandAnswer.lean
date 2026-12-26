module

public import Gacs.Paper.Frontier.WorkBandPins

/-! From the actual decoded narrow fields through the last input
pin, the physical running tape, and every output bit of the upper
interpreter. This theorem does not assume there is a later Finish. -/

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


def Narrow (j : Stage D δ) (o : ℤ) (lo hi : Time) (r : Fin 3) (a : Ten.Input j.U.S) :=
  ∀ k, k < 3*(links j).word → ∀ u ∈ Set.Icc lo hi,
    wedge j.s r (links j) k ((links j).hops k) (heightAt j o (k%(links j).word) u) →
    ∀ l, Desk.decoded (message D.toTower j.n a) (k%(links j).word)
      (getPins j o (k%(links j).word) u l)

theorem Narrow.read {a : Ten.Input j.U.S}
    (arg : Narrow j o lo hi r a) (eq : Equipped D.toTower v) : Feeds j o lo hi r a := by
  intro k h t date region l
  have read := aligned (machine v) (message D.toTower j.n a) _ k h
    (arg k h t date region l)
  rw [←sizeOfInput eq.rule,triple] at read
  exact read

namespace Pass
variable {B : Prop} (g : Pass j o lo hi pivot r B)
include g

def screen := view D.toTower j.n g.rows

variable {a : Ten.Input j.U.S} (eq : Equipped D.toTower v)
    (feedIn : Feeds j o lo hi r a)
include eq feedIn

/-- The same for a pass over any strip, with the launch room supplied. -/
theorem beginFrom (early : launchRoom j o lo r) (x : ℤ) (c : Uniform.closed (Wave.n v (message D.toTower j.n a)) x) :
    g.screen 0 x = Nine.setup (Nine.bigger Uniform.device.work)
      (Nine.letters (Eval.input (machine v) (message D.toTower j.n a) (Desk.multiplier j.s)))
      (Wave.n v (message D.toTower j.n a)) x := by
  have b : x.toNat < j.s.Q := by
    have y := Wave.covers (eq.job _ a) c
    change 0 ≤ x ∧ x < (j.s.Q:ℤ) at y
    omega
  rw [screen,g.rowZero early eq a (g.loadedPins early eq feedIn) b,symbolAt,Int.toNat_of_nonneg c.1,
    coded eq.rule,Wave.n,Desk.length,priced eq.rule]
  rfl

theorem answerFrom (early : launchRoom j o lo r) (i : Fin (message D.toTower j.n a).q) :
    scan D.toTower j.n (j.h (point j o (1+i.val)) g.cut) 1 =
      Nine.binaryLetter (Desk.answer (machine v) (message D.toTower j.n a) i) := by
  let z := message D.toTower j.n a
  let b := eq.job j.n a
  have width : Wave.n v z < j.s.Q := b.paid.1
  have edges : walls D.toTower j.n g.rows (Wave.n v z) := by
    intro x c e
    have k := g.beginFrom eq feedIn early x c
    unfold Uniform.inner at e
    rw [Nine.setup,ite_eq_right e] at k
    exact k
  obtain ⟨steps,service⟩ := g.activity width b.paid.2 (fun _ _ _ => rfl) eq.rule edges
  have trace : Uniform.Run Uniform.device (Eval.input (machine v) z (Desk.multiplier j.s))
      (Wave.n v z) g.screen := ⟨g.beginFrom eq feedIn early,steps⟩
  have pr := (machine v).computes Template.calls
    (Uniform.Fabric.multiplier (Desk.multiplier j.s) j.s.plan.h) z.bottom z.slots
    (Uniform.Fabric.narrow _ _ _ _ b.scalar)
  obtain ⟨schedule,cost,available⟩ := service
  have bit := trace.reads (pr.2 z.triple) (v:=g.cut)
    ⟨schedule,cost.trans g.extendTo,available⟩ i
  change g.screen g.cut (1+(i.val:ℤ)) 1 = _ at bit
  rw [screen,view,rows,date,min_eq_left (le_max_right _ _),
    show (1+(i.val:ℤ)).toNat = 1+i.val by omega] at bit
  exact bit

end Pass

namespace Pass
variable (g : Pass j o lo hi pivot r) {a : Ten.Input j.U.S} (eq : Equipped D.toTower v)
    (feedIn : Feeds j o lo hi r a)
include g eq feedIn

theorem beginAt (x : ℤ) (c : Uniform.closed (Wave.n v (message D.toTower j.n a)) x) :
    g.screen 0 x = Nine.setup (Nine.bigger Uniform.device.work)
      (Nine.letters (Eval.input (machine v) (message D.toTower j.n a) (Desk.multiplier j.s)))
      (Wave.n v (message D.toTower j.n a)) x :=
  g.beginFrom eq feedIn g.earlyStart x c

theorem answer (i : Fin (message D.toTower j.n a).q) :
    scan D.toTower j.n (j.h (point j o (1+i.val)) g.cut) 1 =
      Nine.binaryLetter (Desk.answer (machine v) (message D.toTower j.n a) i) :=
  g.answerFrom eq feedIn g.earlyStart i

end Pass
end
end Gacs.Paper.Frontier.WorkBand
