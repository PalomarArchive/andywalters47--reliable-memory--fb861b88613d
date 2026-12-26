module

public import Gacs.Paper.Uniform.LiveRandomOnce

/-! §19.7. Once the local random interval starts, the only
remaining assignments before Process are paid random broadcasts.
Spare ticks at the end of the last round do not restart them. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access
open scoped Classical
noncomputable section

open Seventeen Desk Desk.Wave
open scoped Template.Eval

open Frontier
variable {s : Level} {p : Plan} {m : ℕ} {v : Literal p m} {d : Seed s}
    {x i : ℤ} {y : Wave.Triple s} {t : ℕ}

namespace Draw
variable {root : Turn.seat s.next x = 0}


def request (p : Plan) (s : Level) (i : ℤ) (k : ℕ) : Need :=
  ⟨s,i,k-beginAge p s,.random,false,.rand,whole drawSlot⟩

theorem remaining (e : Budget p s) (lo : beginAge p s ≤ Wave.count s i t) :
    let a := Wave.count s i t
    let q : Visit := ⟨s,i,p.setup⟩
    (q.compute (clock s a)).pending =
      if a < endAge p s then some (request p s i a) else none := by
  intro a q
  let c := clock s a
  have low : Wave.origin s 2 ≤ a := by unfold beginAge pulse at lo;unfold a;omega
  have eq : q.code = length p s := rfl
  by_cases within : a < Wave.origin s 2 + Eval.span s
  · obtain ⟨g,f,m,r⟩ := Wave.active s i 2 low within
    have act : c.computing = true := decide_eq_true ⟨g,f⟩
    have rd : c.round = 2 := r
    have tick : c.tick = a - Wave.origin s 2 := m
    have unit : c.unit = Eval.unit s := rfl
    have t₀ : beginAge p s ≤ a := lo
    have l : 3*c.unit+2+q.code ≤ c.tick := by unfold beginAge pulse at t₀;omega
    change (q.compute c).pending = _
    rw [Visit.compute,act,rd]
    simp only [show decide (3 ≤ 2) = false by decide,Bool.not_true,Bool.false_or,
      Bool.false_eq_true,ite_false,beq_self_eq_true,Bool.true_and,decide_eq_true_eq]
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
    have iff : (3*c.unit+2+q.code ≤ c.tick ∧ c.tick < 3*c.unit+2+2*q.code) ↔
        a < endAge p s := by unfold endAge beginAge pulse;omega
    simp only [iff]
    split
    · have k : c.tick-(3*c.unit+2+q.code) = a-beginAge p s := by unfold beginAge pulse;omega
      rw [k];rfl
    rfl
  have m : endAge p s ≤ a := by have := tailRoom e;omega
  have pos : 0 < Eval.span s := by unfold Budget Eval.unit at e;omega
  have enough : 3 ≤ c.round := by
    change 3 ≤ (a-s.compute)/Eval.span s
    apply (Nat.le_div_iff_mul_le pos).mpr
    have h : Wave.origin s 2 = s.compute + 2*Eval.span s := rfl
    omega
  change (q.compute c).pending = _
  rw [ite_eq_right m.not_gt, Visit.compute,ite_eq_left (by simp [enough])]
  rfl

end Draw

end
end Gacs.Paper.Uniform.Live.Systematic
