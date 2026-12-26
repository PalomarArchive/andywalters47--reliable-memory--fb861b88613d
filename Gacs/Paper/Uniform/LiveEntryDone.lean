module

public import Gacs.Paper.Uniform.LiveCodecEntry

/-! §19.5 → 19.11. The three physical old complement
words are still present at this member's first Process call. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Recover
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}


def ready (z : Visit) := z.s.compute + (Eval.unit z.s + 6*z.legalPeriod)

theorem bound (z : Visit) (paid : calendarFee z.setup ≤ z.s.plan.R) :
    z.s.compute ≤ ready z ∧ ready z ≤ z.s.process := by
  have a : 6*z.legalPeriod+5*z.code+6*z.s.Q ≤ Eval.unit z.s := (z.phase paid).1
  have b : 4*Eval.unit z.s ≤ Eval.span z.s := by unfold Eval.unit;omega
  have c : 3*Eval.span z.s ≤ z.s.compute := by unfold Eval.span;omega
  have d : z.s.process = z.s.compute + z.s.compute := rfl
  unfold ready;omega

theorem spared (z : Visit) (x : Thread) (l : 1 ≤ b) (r : b ≤ 3) (g : ready z ≤ a) :
    perform z (clock z.s a) x (2*b) = x (2*b) := by
  rw [perform]
  split
  · let c := clock z.s a
    have h : pre z c.round ≤ c.tick-c.unit := by
      unfold pre
      split
      · rename_i h
        change (a-z.s.compute)/(z.s.compute/3) = 0 at h
        have eq := Nat.mod_add_div (a-z.s.compute) (z.s.compute/3)
        rw [h,Nat.mul_zero,Nat.add_zero] at eq
        change 6*z.legalPeriod ≤ (a-z.s.compute)%(z.s.compute/3) - Eval.unit z.s
        unfold ready at g
        omega
      omega
    rw [setup,ite_eq_right h.not_gt]
    unfold stage
    split_ifs <;> first | rfl | (rw [Systematic.transfer,ite_eq_right (by omega)])
  rfl

variable {root : Turn.seat s.next x = 0} {y : Wave.Triple s}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s)
    (room : Slot.boxes ≤ mailCount s)
    (r : Wave.inside s.next i)
    (lo : s.next.compute ≤ Wave.count s.next i t)
    (hi : t < date s.next i s.next.process)

include h reads md cd room r

theorem oldAt (l : 1 ≤ b) (e : b ≤ 3) :
    atAge v d x i s.next.process b = atAge v d x i s.next.compute b := by
  let z : Visit := ⟨s.next,i,p.setup⟩
  obtain ⟨a,c⟩ := bound z reads.cost.ready
  change s.next.compute ≤ ready z at a
  change ready z ≤ s.next.process at c
  have g : needed (2*b) := by unfold needed watch;omega
  funext j
  have step (t : ℕ) (l₀ : date s.next i (ready z) ≤ t)
      (e₀ : t ≤ date s.next i s.next.process) :
      thread v d x i j t (2*b) = thread v d x i j (date s.next i (ready z)) (2*b) := by
    induction t,l₀ using Nat.le_induction with
    | base => rfl
    | succ n lower ih =>
      have p₁ : ready z ≤ Wave.count s.next i n := by unfold date at lower;unfold Wave.count;omega
      have active : Parity.Warp.ordinary (first s.next p i n) := by
        apply Parity.Warp.other (v:=z)
        intro r hr
        exact hr.2.not_ge ((Parity.Warp.range z r).2.2.trans p₁)
      exact (projectCall h reads md cd room r (a.trans p₁) (by omega) (.inr active) j _ g).trans
        ((spared z _ l e p₁).trans (ih (by omega)))
  have init : thread v d x i j (date s.next i (ready z)) (2*b) =
      thread v d x i j (date s.next i s.next.compute) (2*b) := by
    rcases cd with f|⟨codec,setup,r₀,ok⟩
    · have p := (flows h reads md (.inl f) room r f j).entry0 b l e
      simpa only [placed,preparing,sampleAt,shifted,day,pre,Wave.origin,Fin.val_zero,
        ite_true,zero_mul,Nat.add_zero,ready,z] using p
    have q := (complete h reads md setup codec room ok r j).entry0 b l e
    simp only [placed,preparing,sampleAt,shifted,pre,Wave.origin,Fin.val_zero,
      ite_true,zero_mul,Nat.add_zero] at q
    change Parity.Warp.view z (thread v d x i j) (day z (Parity.Warp.ready z)) (2*b) =
      Parity.Warp.view z (thread v d x i j) (day z z.s.compute) (2*b) at q
    rw [Parity.Warp.view,Parity.Warp.later le_rfl,Parity.Warp.view,Parity.Warp.origin] at q
    exact q
  have h₀ := (step _ (by unfold date;omega) le_rfl).trans init
  simpa only [atAge,thread,lowPin _ _ (show b < 22 by omega)] using h₀


end
end Gacs.Paper.Uniform.Live.Systematic.Recover
