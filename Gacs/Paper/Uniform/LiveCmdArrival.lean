module

public import Gacs.Paper.Uniform.LiveCmdEcho
public import Gacs.Paper.Uniform.LiveRoundChoice

/-! §19.6–7 through the last §19.11 reads. At each site's
own Process entry the command is that of the true upper call:
two of the three round banks hold it, and the closing age votes.
It remains in the same physical register until this site's
own Finish, with no common-time capture assumption. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Nine Twelve Thirteen Seventeen Template Frontier Access
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x : ℤ} {root : Turn.seat s.next x = 0} {y : Triple s}

/-- Two banks holding the same word decide the vote, whatever the third holds. -/
theorem chosen {V : Votes} {w : ℕ} {bad : Fin 3}
    (g : ∀ r, r ≠ bad → RoundCast.bank r V = w) : RoundCast.choose V = w := by
  change RoundCast.vote V.joined V.broadcast V.order = w
  apply (RoundCast.decided V.joined V.broadcast V.order).1 w
  fin_cases bad
  · exact .inr (.inr ⟨(bank_one V).symm.trans (g 1 (by decide)),
      (bank_two V).symm.trans (g 2 (by decide))⟩)
  · exact .inr (.inl ⟨(bank_zero V).symm.trans (g 0 (by decide)),
      (bank_two V).symm.trans (g 2 (by decide))⟩)
  · exact .inl ⟨(bank_zero V).symm.trans (g 0 (by decide)),
      (bank_one V).symm.trans (g 1 (by decide))⟩

namespace Colonies
variable (h : Colonies v d) (reads : TwoReads v d root y)
    {i : ℤ} (a : inside s.next i)
include h reads a

/-- Through all calls of the closing age the two good banks keep the command. -/
theorem closing {bad : Fin 3} (g : ∀ r, r ≠ bad → Inputs (d.trace v y root) r) {t : ℕ}
    (lo : date s.next i (s.next.process-1) ≤ t) (hi : t ≤ entry s.next i) :
    ∀ r, r ≠ bad → RoundCast.bank r (d.ballot v x t i) = intended v y := by
  have ⟨a0,a1⟩ := a
  obtain ⟨big,quart⟩ := roomy reads.cost
  have sk := sides _ _ a
  have st := stages s.next
  induction t, lo using Nat.le_induction with
  | base =>
    intro r ne
    have top := (room s.next r).1
    exact h.banked reads (g r ne) a (by unfold echoFrom date; omega) le_rfl
  | succ n l ih =>
    have prev := ih (by omega)
    have cnt : count s.next i n + 1 = s.next.process := by
      rw [entry_date] at hi
      unfold date at l hi
      unfold count
      omega
    have fin : n < finalBound s.next := by
      rw [entry_date] at hi
      unfold date at hi
      unfold finalBound
      omega
    have warm : 65*s.next.Q ≤ n := by
      have := Fabric.available s.next
      unfold date at l
      omega
    intro r ne
    by_cases last : r = 2
    · subst last
      have c := d.kept v y root (finalReach _) h.lasts
      have age : Eval.age (d.site v x n i).blur = count s.next i n := c.age n fin i a warm
      rw [bank_two,Seed.closeStep (i := i) (h.lasts _ fin) reads.cost
        (by rw [age]; exact cnt)]
      exact chosen prev
    have top := (room s.next r).1
    rw [h.bankNext root reads.cost r a warm fin (fun e => (last e).elim),
      castAt_rest (.inr (by omega)) (by omega)]
    exact prev r ne

theorem commandAtEntry :
    (d.ballot v x (entry s.next i) i).order = intended v y := by
  obtain ⟨bad,g⟩ := reads.two
  obtain ⟨e,_,_,_,_⟩ := arrival s.next a
  obtain ⟨n,en⟩ : ∃ n, n+1 = entry s.next i := ⟨entry s.next i-1,by omega⟩
  have sk := sides _ _ a
  have st := stages s.next
  have dates : date s.next i (s.next.process-1) ≤ n ∧ n < finalBound s.next ∧
      65*s.next.Q ≤ n ∧ count s.next i n + 1 = s.next.process := by
    have := Fabric.available s.next
    rw [entry_date] at en
    unfold date at en ⊢
    unfold finalBound count
    omega
  obtain ⟨lo,fin,warm,cnt⟩ := dates
  have all := h.closing reads a g lo (by omega)
  have c := d.kept v y root (finalReach _) h.lasts
  have age : Eval.age (d.site v x n i).blur = count s.next i n := c.age n fin i a warm
  rw [← en,Seed.closeStep (i := i) (h.lasts _ fin) reads.cost (by rw [age]; exact cnt)]
  exact chosen all

theorem retained {t : ℕ} (lo : entry s.next i ≤ t) (hi : t ≤ date s.next i s.next.U) :
    (d.ballot v x t i).order = intended v y := by
  have f := sides _ _ a
  have g : s.next.Q ≤ s.next.compute := Fabric.available _
  have j : s.next.process = s.next.compute + s.next.compute := rfl
  obtain ⟨big,quart⟩ := roomy reads.cost
  have top := (room s.next 2).1
  have ⟨a0,a1⟩ := a
  induction t, lo using Nat.le_induction with
  | base => exact h.commandAtEntry reads a
  | succ t e ih =>
    have time : t < 132*(s.next.U+s.next.process) := by unfold date at hi; omega
    have k : s.next.process ≤ count s.next i t ∧ count s.next i t < s.next.U := by
      rw [entry_date] at e
      unfold date at e hi
      unfold count
      omega
    have clk := (h.sound _ time (warm (i:=i) (by omega))).clock
    have age : Eval.age (d.site v x t i).blur = count s.next i t :=
      (Seed.aged (root := root) clk a).trans (Nat.mod_eq_of_lt k.2)
    have step := Seed.roundStep (root := root) clk reads.cost a 2
      (by intro _; rw [age]; omega)
    rw [age,castAt_rest (.inr (by omega)) (by omega),bank_two,bank_two] at step
    exact step.trans (ih (by omega))

end Colonies

end
end Gacs.Paper.Uniform.Live.Desk.Wave
