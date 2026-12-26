module

public import Gacs.Paper.Uniform.LiveCmdShift

/-! §19.6–7. From the gathered command address to the whole colony,
inside the same round. Each bit uses the same outward direction and
the same Q physical calls, independent of the order width. Afterwards
the bank is left alone until the closing age. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Nine Twelve Thirteen Seventeen Template Frontier Access
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x : ℤ} {root : Turn.seat s.next x = 0} {y : Triple s}

theorem inwardSite {s : Level} {k i : ℤ} (a : inside s i) (c : inside s k) (ne : i ≠ k) :
    inside s (Eval.inward k i) := by
  unfold inside at *
  unfold Eval.inward
  split <;> omega

namespace Colonies
variable (h : Colonies v d) (reads : TwoReads v d root y)
    {r : Fin 3} (u : Inputs (d.trace v y root) r)
include h reads u

def spreading (j : ℕ) :
    Eval.Sweep s.next.Q s.next.Q (mouth s.next) ((intended v y).testBit j)
      (fun k i => (RoundCast.bank r (d.ballot v x (echoFrom s.next r+k) i)).testBit j) where
  puts _ _ := True
  dates := id
  order := monotone_id
  deadline := le_rfl
  source := mouthSite reads.cost
  retained i a k e n := (n trivial).elim
  write i a k e _ := by
    have a' : inside s.next i := a
    have ⟨a0,a1⟩ := a'
    have fit := commandSpace reads.cost
    have one := windowSize s.next
    obtain ⟨big,quart⟩ := roomy reads.cost
    have top := (room s.next r).1
    have sk := sides _ _ a'
    have st := stages s.next
    have lo : origin s.next r + 3*Eval.unit s.next + 4*s.next.Q + 2*i.toNat ≤
        count s.next i (echoFrom s.next r+k) := by
      unfold echoFrom count
      omega
    have hi : count s.next i (echoFrom s.next r+k) <
        origin s.next r + 3*Eval.unit s.next + 14*s.next.Q := by
      unfold echoFrom count
      omega
    rw [← Nat.add_assoc,h.bankNext root reads.cost r a' (by unfold echoFrom; omega)
      (by unfold echoFrom finalBound; omega) (fun _ => by omega),
      castAt_echo lo hi (by omega)]
    by_cases q : i = (mouth s.next:ℤ)
    · rw [ite_eq_left (beq_iff_eq.mpr q),ite_eq_left q,q,
        h.headKept reads u (by unfold gather echoFrom; omega) (by unfold echoFrom; omega)]
    rw [ite_eq_right (fun e => q (beq_iff_eq.mp e)),ite_eq_right q]
  paid k e i a := ⟨k,le_rfl,Nat.lt_succ_self _,trivial⟩

theorem spread {i : ℤ} (a : inside s.next i) :
    RoundCast.bank r (d.ballot v x (echoFrom s.next r+s.next.Q) i) = intended v y := by
  apply Nat.eq_of_testBit_eq
  intro j
  exact (h.spreading reads u j).all i a

/-- While some site may still echo, the whole row already agrees. -/
theorem settled {t : ℕ} (lo : echoFrom s.next r+s.next.Q ≤ t) (hi : t ≤ restFrom s.next r) :
    ∀ i, inside s.next i → RoundCast.bank r (d.ballot v x t i) = intended v y := by
  induction t, lo using Nat.le_induction with
  | base => exact fun i a => h.spread reads u a
  | succ n l ih =>
    intro i a
    have prev := ih (by omega)
    have ⟨a0,a1⟩ := a
    have fit := commandSpace reads.cost
    obtain ⟨big,quart⟩ := roomy reads.cost
    have top := (room s.next r).1
    have sk := sides _ _ a
    have st := stages s.next
    have early : count s.next i n + 1 < s.next.process := by
      unfold restFrom at hi
      unfold count
      omega
    rw [h.bankNext root reads.cost r a (by unfold echoFrom at l; omega)
      (by unfold restFrom at hi; unfold finalBound; omega) (fun _ => by omega)]
    by_cases late : origin s.next r + 3*Eval.unit s.next + 14*s.next.Q ≤ count s.next i n
    · rw [castAt_rest (.inr late) (by omega)]
      exact prev i a
    have lo' : origin s.next r + 3*Eval.unit s.next + 4*s.next.Q + 2*i.toNat ≤
        count s.next i n := by
      unfold echoFrom at l
      unfold count
      omega
    rw [castAt_echo lo' (by omega) (by omega)]
    by_cases q : i = (mouth s.next:ℤ)
    · rw [ite_eq_left (beq_iff_eq.mpr q)]
      exact prev i a
    rw [ite_eq_right (fun e => q (beq_iff_eq.mp e))]
    exact prev _ (inwardSite a (mouthSite reads.cost) q)

/-- At every site the round's word stays until that site's closing age. -/
theorem banked {i : ℤ} (a : inside s.next i) {t : ℕ}
    (lo : echoFrom s.next r+s.next.Q ≤ t) (hi : t ≤ date s.next i (s.next.process-1)) :
    RoundCast.bank r (d.ballot v x t i) = intended v y := by
  have ⟨a0,a1⟩ := a
  obtain ⟨big,quart⟩ := roomy reads.cost
  have top := (room s.next r).1
  have sk := sides _ _ a
  have st := stages s.next
  have first : echoFrom s.next r+s.next.Q ≤ restFrom s.next r := by
    unfold echoFrom restFrom
    omega
  by_cases e : t ≤ restFrom s.next r
  · exact h.settled reads u lo e i a
  have from' : restFrom s.next r ≤ t := by omega
  clear lo e
  induction t, from' using Nat.le_induction with
  | base => exact h.settled reads u first le_rfl i a
  | succ n l ih =>
    have late : origin s.next r + 3*Eval.unit s.next + 14*s.next.Q ≤ count s.next i n := by
      unfold restFrom at l
      unfold count
      omega
    have small : count s.next i n + 1 < s.next.process := by
      unfold date at hi
      unfold count
      omega
    rw [h.bankNext root reads.cost r a (by unfold restFrom at l; omega)
      (by unfold date at hi; unfold finalBound; omega) (fun _ => by omega),
      castAt_rest (.inr late) (by omega)]
    exact ih (by omega)

end Colonies

end
end Gacs.Paper.Uniform.Live.Desk.Wave
