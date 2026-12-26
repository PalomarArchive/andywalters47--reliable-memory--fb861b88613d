module

public import Gacs.Paper.Frontier.WorkBandWire

/-! The final argument latch follows from a real stamp and every
subsequent real call. Repeated stamps may overwrite each other.
After the last one that advances the age, the held pin survives. -/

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
variable {B : Prop} (g : Pass j o lo hi pivot r B)
include g
variable (fee : launchRoom j o lo r)
include fee

variable {a : Ten.Input j.U.S} (eq : Equipped D.toTower v)
    (feedIn : Feeds j o lo hi r a) (active : k < 3*(links j).word)
include eq feedIn active

theorem latch (slot : i = (links j).base + k)
    (inside : u ∈ Set.Icc lo hi) (out : t ∈ Set.Icc lo hi)
    (call : Gap15.producedAt j.A (point j o i) u t)
    (low : stageAge j.s r (links j) k ≤ heightAt j o i u)
    (high : heightAt j o i u ≤ resetAge j.s r) :
    (cable D.toTower j.n (j.h (point j o i) t)).2 =
      if heightAt j o i u = stageAge j.s r (links j) k then Nine.bitAt (argBits D.toTower j.n a) k
      else (cable D.toTower j.n (j.h (point j o i) u)).2 := by
  subst i
  have bound : (links j).reach < j.s.Q := (cost eq _ a).1
  have on : (links j).base + k < j.s.Q :=
    lt_trans (Nat.add_lt_add_left active _) bound
  obtain ⟨l,_,h⟩ := g.written fee eq a on inside out (le_self_add.trans low) high call
  rcases low.eq_or_lt with same|later
  · have lane : wedge j.s r (links j) k 0 (heightAt j o ((links j).base+k) u) := by
      unfold wedge;omega
    have read := g.signal fee (d:=0) (i:=(links j).base+k) eq feedIn active rfl (Nat.zero_le _) inside out call lane
    rw [ite_eq_left same.symm,←read,h,same.symm,stageAge,Nat.add_sub_cancel_left]
    exact Geometry.capture _ active _
  rw [ite_eq_right later.ne',h]
  exact Geometry.later (links j) (k:=k) (by unfold stageAge at later;omega) _

set_option maxHeartbeats 700000 in
theorem delivered (slot : i = (links j).base + k) (range : w ∈ Set.Icc lo hi)
    (age : heightAt j o i w = resetAge j.s r) :
    (cable D.toTower j.n (j.h (point j o i) w)).2 = Nine.bitAt (argBits D.toTower j.n a) k := by
  let x := point j o i
  let phase := stageAge j.s r (links j) k
  have budget := cost eq j.n a
  have endBound : (links j).reach < j.s.Q := budget.1
  have on : i < j.s.Q := slot.trans_lt (lt_trans (Nat.add_lt_add_left active _) endBound)
  have snap : wedge j.s r (links j) k 0 phase := ⟨le_self_add,le_self_add⟩
  have atT := travel g.passage.room budget.2 active (Nat.zero_le _) snap
  have floor : threshold j.s r ≤ phase := by
    have h := (interval j.s r g.passage.room).2.2.2
    have z : sendAge j.s r ≤ phase := atT.2.1
    unfold sendAge Desk.begin at z
    unfold threshold
    omega
  have early : heightAt j o i lo < phase := by have q := fee i on;omega
  have whole := g.passage.run on
  have life : MemberRun j.A x lo w := ⟨j.ground,range.1,
    fun t e => whole.live _ ⟨e.1,e.2.trans range.2⟩,
    fun t e => whole.tests _ ⟨e.1,e.2.trans range.2⟩⟩
  have safe := fun t (h : t ∈ Set.Icc lo w) =>
    Ballot.notCut g.passage.strip on g.passage.time t ⟨h.1,h.2.trans range.2⟩
  obtain ⟨_,_,_,_,_,_,_,hit,_⟩ := Ballot.sourceAt life safe phase 0
    (fun z => (cable D.toTower j.n z).2) (fun _ => Nine.bitAt (argBits D.toTower j.n a) k)
    (by
      intro f h l changed
      obtain ⟨d,read,old⟩ := PairGrid.active (A:=j.A) f life l changed
      refine ⟨d,read,old,?_⟩
      intro lower
      change phase ≤ heightAt j o i d at lower
      have before := (f.point l).2.1
      have late : lo ≤ d := by
        by_contra! e
        have same : j.h x lo = j.h x d := read.held _ e.le
          ((f.point l.le).1.trans_lt (f.strict _ _ (Nat.lt_succ_self _) l))
        apply early.not_ge
        change phase ≤ Ballot.ageAt j x lo
        unfold Ballot.ageAt
        rw [same]
        exact lower
      have dw := read.before.le.trans before
      have last := dw.trans range.2
      have warm := g.passage.thawed fee on late last (by omega)
      have up : heightAt j o i d ≤ resetAge j.s r :=
        le_trans (g.passage.strip.monotone on warm.le dw range.2) age.le
      exact g.latch fee eq feedIn active slot ⟨late,last⟩ ⟨(f.point l).1,before.trans range.2⟩
        read.called lower up)
    early (atT.2.2.1.trans_eq age.symm)
  exact hit.symm

omit active in
theorem loadedPins : g.ready a := by
  intro i on u start act age l h
  let k := i - (links j).base
  have slot : i = (links j).base + k := (Nat.add_sub_of_le l).symm
  have active : k < 3*(links j).word := by
    change i < (links j).base + 3*(links j).word at h
    omega
  exact g.delivered fee eq feedIn active slot ⟨le_self_add.trans start.le,
    act.before.le.trans (g.launch i on).ends⟩ age

end Pass
end
end Gacs.Paper.Frontier.WorkBand
