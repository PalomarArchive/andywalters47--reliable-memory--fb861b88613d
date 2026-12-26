module

public import Gacs.Paper.Uniform.LiveCmdTick
public import Gacs.Paper.Frontier.WorkBandReturn
public import Gacs.Paper.Uniform.LiveCmdMouth

/-! §19.7. A nonvacant control response forces the high bit of
the two-bit activity tag. No validity assumption about the other
output digits, the later acknowledgement or Finish is used. -/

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

namespace Orders
open Caller

theorem flag (p : Plan) (x : Sample) : (p.active x).testBit 1 = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,pow_one]
  unfold Plan.active Live.Orders.emit Bus.encodeOrder
  dsimp only
  change (2+4*_ + (updateBranch x.s (current x).head).toNat)/2%2 = 1
  have := Bool.toNat_le (updateBranch x.s (current x).head)
  omega

theorem highBit (v : Literal p m) (x : Sample) (fit : Shape m x)
    (old : x.data.center.2.1.kind ≠ .vac) (kept : ((machine v).updated x).kind ≠ .vac) :
    ∃ pos : Fin x.q, 1+pos.val = 1+(Binary.width x.s+x.slots.utility+(3+1)) ∧
      Desk.answer (machine v) x pos = true := by
  let B := x.slots.bus x.bottom
  let a : Fin B.orderBits := ⟨1, width x.bottom⟩
  have good : (Template.next x).kind ≠ .vac := by
    change (Control.put _ _).kind ≠ .vac at kept
    rw [Control.put_kind] at kept
    exact kept
  have h := v.orders (extra m) (suffix m) x fit good old a
  exact ⟨Fin.natAdd x.trailer (Fin.natAdd 3 a),rfl,h.trans (flag p x.blur)⟩

variable {z : Ten.Input j.U.S}
theorem emit (eq : Equipped D.toTower v)
    (old : (message D.toTower j.n z).data.center.2.1.kind ≠ .vac)
    (kept : ((machine v).updated (message D.toTower j.n z)).kind ≠ .vac) :
    ∃ idx : Fin (message D.toTower j.n z).q,
      1+idx.val = Wave.mouth j.s+1 ∧
        Desk.answer (machine v) (message D.toTower j.n z) idx = true := by
  let arg : Ten.Input (D.floor (j.n+2)).S :=
    ⟨Upper.vacancy _ _,fun _ => Upper.vacancy _ _,fun _ => false⟩
  obtain ⟨idx,loc,yes⟩ := highBit v _ ((eq.job (j.n+1) arg).shape _ rfl) old kept
  refine ⟨idx,?_,yes⟩
  change 1+idx.val = 1+(Binary.width j.s.next+utility j.s.next+(3+1)) at loc
  unfold Wave.mouth payloadStart
  omega

theorem door (eq : Equipped D.toTower v) (z : Ten.Input j.U.S) :
    Wave.mouth j.s+1 < j.s.Q := by
  have width := width j.s
  have h := (eq.job j.n z).narrow
  change Binary.width j.s.next + utility j.s.next + (3+Store.wide j.s) < j.s.Q at h
  unfold Wave.mouth payloadStart
  omega

theorem present (eq : Equipped D.toTower v)
    (old : (message D.toTower j.n z).data.center.2.1.kind ≠ .vac)
    (kept : ((machine v).updated (message D.toTower j.n z)).kind ≠ .vac)
    (b : Stretch j o lo hi pivot) (data : Feeds j o lo hi r z)
    (date : t ∈ Set.Icc lo hi)
    (low : Ballots.beginAge j.s r ≤ heightAt j o (Wave.mouth j.s+1) t)
    (high : heightAt j o (Wave.mouth j.s+1) t < Ballots.endAge j.s r) :
    Field.terminal D.toTower j.n (j.h (point j o (Wave.mouth j.s+1)) t) = true := by
  obtain ⟨g,atT⟩ := b.cutAt (door eq z) date (le_trans (Nat.le_add_right _ 2) low) high.le
  obtain ⟨idx,site,yes⟩ := emit eq old kept
  have e := g.answer eq data idx
  rw [atT,site,←j.gridline,yes] at e
  exact terminalScan _ _ _ e

end Orders
end
end Gacs.Paper.Frontier.WorkBand
