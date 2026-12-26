module

public import Gacs.Paper.Uniform.LiveReturnGuard

/-! §19.11. During the pointwise drawer sweep, the only writable
ordinary low slots are the three gate inputs, the result and the
answer. In particular, neither the first post nor an argument can
be overwritten by this sweep. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.ReadBack
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair Recover
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}


variable {g : TableAt} {ok : ℕ → Prop} {q : Task} {L : Place} {f : ℕ → Act}
    {r r₀ r₁ n₀ n₁ n₂ : ℕ} {y : Wave.Triple s}

def drawerSafe (b : ℕ) := b < 22 ∨ (25 < b ∧ b < 28)

theorem oneWrite (b : ℕ) (a : Act) :
    installs (assign (fun o => o.act (low b) a)) (Repair.modify b a) := by
  refine ⟨rfl,fun o l r => ⟨l,r,?_⟩⟩
  intro k e
  change Mail.code (o.act (low b) a) k false = _
  by_cases h : k = b
  · have y := (Prod.mk.inj e).1
    simp [Mail.code,Orders.act,low,Repair.modify,h] at y ⊢
    exact y
  simp only [Mail.code,Orders.act,low,Mail.equality,h,false_and,ite_false,Repair.modify]
  exact e

theorem gatherPart {w ℓ : ℕ} (c : Command s.next w ℓ) (j : Box s.next)
    (i : ℤ) (setup age : ℕ) :
    Excludes s ((Visit.mk s.next i setup).doOne c j age) drawerSafe := by
  simp only [Visit.doOne]
  split
  · rename_i a
    have q : age / (20*s.next.Q) < 3 := by
      have g := (stages s.next).1
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    split
    · exact vacated _ _
    apply singleLane s (b:=Slot.toUpdate (age/(20*s.next.Q)))
    · unfold Slot.toUpdate;omega
    intro k _ r
    unfold drawerSafe at r
    have := Nat.zero_le (age/(20*s.next.Q))
    unfold Slot.toUpdate;omega
  split
  · split
    · apply fromLocal (oneWrite Slot.updated _)
      intro k _ h
      have : k ≠ Slot.updated := by unfold drawerSafe at h;unfold Slot.updated;omega
      rw [Repair.modify,ite_eq_right this]
    exact vacated _ _
  apply singleLane s (b:=resultSlot) _ _ _ _ (by decide)
  intro k _ r
  unfold drawerSafe at r
  unfold resultSlot Slot.plUpdate;omega

theorem drawerGuard {w ℓ : ℕ} (c : Command s.next w ℓ) (p : Plan) (i : ℤ) (t : ℕ) :
    Excludes s ((visitAt p s i).fillBank c t) drawerSafe := by
  unfold Visit.fillBank
  dsimp only
  split
  · exact gatherPart c _ i p.setup _
  exact vacated _ _


end
end Gacs.Paper.Uniform.Live.Systematic.ReadBack
