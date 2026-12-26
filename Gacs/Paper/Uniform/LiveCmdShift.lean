module

public import Gacs.Paper.Uniform.LiveCmdVote

/-! §19.6–7. Each round gathers its own command word by following every
requested bit at most one physical step to the right per call. A site
outside the command interval can have arbitrary stale bits. None can
survive in the W-bit command at its left end. A site further right
stops gathering later, so the left end is never fed by an echo. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Nine Twelve Thirteen Seventeen Template Frontier Access
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x : ℤ} {root : Turn.seat s.next x = 0} {y : Triple s}


private theorem least (b : Bool) (W n : ℕ) :
    (suffixWord W b n).testBit 0 = b := by
  rw [suffixWord,Nat.testBit_zero,Bus.low_digit (show b.toNat < 2 by have := Bool.toNat_le b; omega)]
  cases b <;> rfl

private theorem follow (b : Bool) {W j : ℕ} (n : ℕ) (h : j+1 < W) :
    (suffixWord W b n).testBit (j+1) = n.testBit j := by
  rw [suffixWord,Nat.testBit_add_one,Bus.high_digit (show b.toNat < 2 by have := Bool.toNat_le b; omega),
    Nat.testBit_mod_two_pow,decide_eq_true (show j < W-1 by omega),Bool.true_and]

namespace Colonies
variable (h : Colonies v d) (reads : TwoReads v d root y)
    {r : Fin 3} (u : Inputs (d.trace v y root) r)
include h reads u

private theorem gatherStep {j n : ℕ} (digit : j < Store.wide s.next)
    (lo : gather s.next r ≤ n) (hi : n < gatherStop s.next r (mouth s.next+(j:ℤ))) :
    RoundCast.bank r (d.ballot v x (n+1) (mouth s.next+(j:ℤ))) =
      suffixWord (Store.wide s.next) ((intended v y).testBit j)
        (RoundCast.bank r (d.ballot v x n (mouth s.next+(j:ℤ)+1))) := by
  have range := slotRange s.next digit
  have a := commandSite reads.cost range
  have ⟨a0,a1⟩ := a
  obtain ⟨big,quart⟩ := roomy reads.cost
  have top := (room s.next r).1
  have sk := sides _ _ a
  have src := atSource s.next r _ a lo
  have cnt : count s.next (mouth s.next+(j:ℤ)) n < origin s.next r + 3*Eval.unit s.next +
      4*s.next.Q + 2*((mouth s.next:ℤ)+(j:ℤ)).toNat := by
    unfold gatherStop date at hi
    unfold count
    omega
  have blk : count s.next (mouth s.next+(j:ℤ)) n < origin s.next r + Eval.span s.next := by
    omega
  have fin : n < finalBound s.next := by
    unfold gatherStop date at hi
    unfold finalBound
    omega
  have warm : 65*s.next.Q ≤ n := by unfold gather at lo; omega
  rw [h.bankNext root reads.cost r a warm fin (fun _ => by omega),
    castAt_gather src cnt blk range,h.digitAt reads.cost u digit lo fin.le blk]

theorem shifted {j k t : ℕ} (bound : j+k < Store.wide s.next)
    (lo : gather s.next r + k + 1 ≤ t) (hi : t ≤ gatherStop s.next r (mouth s.next+(j:ℤ))) :
    (RoundCast.bank r (d.ballot v x t (mouth s.next+(j:ℤ)))).testBit k =
      (intended v y).testBit (j+k) := by
  induction k generalizing j t with
  | zero =>
    obtain ⟨n,rfl⟩ : ∃ n, t = n+1 := ⟨t-1,by omega⟩
    rw [h.gatherStep reads u (by omega) (by omega) (by omega),least]
    rfl
  | succ k ih =>
    obtain ⟨n,rfl⟩ : ∃ n, t = n+1 := ⟨t-1,by omega⟩
    rw [h.gatherStep reads u (by omega) (by omega) (by omega),follow _ _ (by omega)]
    have step := near s.next (mouth s.next+(j:ℤ)) (j := mouth s.next+((j+1:ℕ):ℤ))
      ⟨by omega,by omega⟩
    have g := ih (j := j+1) (t := n) (by omega) (by omega) (by
      unfold gatherStop date at hi ⊢
      omega)
    rw [show (mouth s.next:ℤ)+(j:ℤ)+1 = mouth s.next+((j+1:ℕ):ℤ) by omega,
      show j+(k+1) = j+1+k by omega]
    exact g

theorem gathered {t : ℕ} (lo : gather s.next r + Store.wide s.next ≤ t)
    (hi : t ≤ gatherStop s.next r (mouth s.next)) :
    RoundCast.bank r (d.ballot v x t (mouth s.next)) = intended v y := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases l : k < Store.wide s.next
  · have e := h.shifted reads u (j := 0) (k := k) (t := t) (by omega) (by omega)
      (by rw [Nat.cast_zero,add_zero]; exact hi)
    simpa only [Nat.cast_zero,add_zero,zero_add] using e
  have up := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt l)
  rw [Nat.testBit_lt_two_pow ((ballot_fits v d x r t _).trans_le up),
    Nat.testBit_lt_two_pow (intended_fits.trans_le up)]

/-- The left end keeps its gathered word: it never copies during the echo
and is not written after its own round. -/
theorem headKept {t : ℕ} (lo : gather s.next r + Store.wide s.next ≤ t)
    (hi : t ≤ 132*(s.next.process-1)) :
    RoundCast.bank r (d.ballot v x t (mouth s.next)) = intended v y := by
  have a := mouthSite reads.cost
  have fit := commandSpace reads.cost
  have one := windowSize s.next
  obtain ⟨big,quart⟩ := roomy reads.cost
  have top := (room s.next r).1
  have sk := sides _ _ a
  have st := stages s.next
  have first : gather s.next r + Store.wide s.next ≤ gatherStop s.next r (mouth s.next) := by
    unfold gather gatherStop date
    omega
  by_cases e : t ≤ gatherStop s.next r (mouth s.next)
  · exact h.gathered reads u lo e
  have from' : gatherStop s.next r (mouth s.next) ≤ t := by omega
  clear lo e
  induction t, from' using Nat.le_induction with
  | base => exact h.gathered reads u first le_rfl
  | succ n l ih =>
    have cnt : origin s.next r + 3*Eval.unit s.next + 4*s.next.Q +
        2*(mouth s.next:ℤ).toNat ≤ count s.next (mouth s.next) n := by
      unfold gatherStop date at l
      unfold count
      omega
    have small : count s.next (mouth s.next) n + 1 < s.next.process := by
      unfold count
      omega
    rw [h.bankNext root reads.cost r a (by unfold gatherStop date at l; omega)
      (by unfold finalBound; omega) (fun _ => by omega),castAt_head rfl (.inr cnt)]
    exact ih (by omega)

end Colonies

end
end Gacs.Paper.Uniform.Live.Desk.Wave
