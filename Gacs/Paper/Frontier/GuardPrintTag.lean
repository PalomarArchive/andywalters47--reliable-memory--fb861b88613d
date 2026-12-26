module

public import Gacs.Paper.Frontier.WorkBandTag

/-! A stopped argument can be excluded from the sampling job if a
Wipe would have produced a dormant output with the wrong direction.
First read the two actual bits of the interpreted order. -/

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

namespace Scrub
open Orders
open Caller


theorem cleared (v : Literal p m) (x : Sample) (old : x.data.center.2.1.kind = .vac)
    (j : Fin (x.slots.bus x.bottom).orderBits) :
    (x.slots.bus x.bottom).order (v.out (extra m) (suffix m) x) j = (1:ℕ).testBit j.val := by
  let b := x.slots.bus x.bottom
  let u := (v.program (extra m) (suffix m)).rows calls
  let n : Fin x.q := Fin.natAdd (b.control+b.utility) (Fin.natAdd b.portBits j)
  have a : n.val = x.order+j.val := (Nat.add_assoc _ _ _).symm
  change Boot.out u x n = _
  have k := narrow_room x
  have g : Binary.width x.s ≤ x.trailer := Nat.le_add_right _ _
  rw [Boot.outside _ _ _ (Or.inr (by omega)),Template.Rows.bits,
    ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    a,Nat.add_sub_cancel_left]
  have e : u.order x = 1 := ite_eq_left (show Writer.resetAt x from Or.inr old)
  rw [e]

variable {z : Ten.Input j.U.S}
theorem emit (idx : ℕ) (small : idx ≤ 1)
    (old : (message D.toTower j.n z).data.center.2.1.kind = .vac) :
    ∃ pos : Fin (message D.toTower j.n z).q,
      1+pos.val = Wave.mouth j.s+idx ∧
      Desk.answer (machine v) (message D.toTower j.n z) pos = (1:ℕ).testBit idx := by
  let x := message D.toTower j.n z
  let B := x.slots.bus x.bottom
  let a : Fin B.orderBits := ⟨idx,lt_of_le_of_lt small (Orders.width j.s)⟩
  have h := cleared v x old a
  refine ⟨Fin.natAdd x.trailer (Fin.natAdd 3 a),?_,h⟩
  change 1+(Binary.width j.s.next+utility j.s.next+(3+idx)) = _
  unfold Wave.mouth payloadStart
  omega
theorem present (idx : ℕ) (small : idx ≤ 1) (eq : Equipped D.toTower v)
    (old : (message D.toTower j.n z).data.center.2.1.kind = .vac)
    (b : Stretch j o lo hi pivot) (data : Feeds j o lo hi r z)
    (date : t ∈ Set.Icc lo hi)
    (low : Ballots.beginAge j.s r ≤ heightAt j o (Wave.mouth j.s+idx) t)
    (high : heightAt j o (Wave.mouth j.s+idx) t < Ballots.endAge j.s r) :
    Field.terminal D.toTower j.n (j.h (point j o (Wave.mouth j.s+idx)) t) = (1:ℕ).testBit idx := by
  have on := door eq z
  have siteSmall : Wave.mouth j.s+idx < j.s.Q := by omega
  obtain ⟨c,atT⟩ := b.cutAt siteSmall date (le_trans (Nat.le_add_right _ 2) low) high.le
  obtain ⟨pos,site,yes⟩ := emit (v:=v) (j:=j) (z:=z) idx small old
  have e := c.answer eq data pos
  rw [atT,site,←j.gridline,yes] at e
  exact terminalScan _ _ _ e
end Scrub
end
end Gacs.Paper.Frontier.WorkBand


