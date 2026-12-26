module

public import Gacs.Paper.Uniform.LiveReaderQuiet
public import Gacs.Paper.Uniform.LiveCallerFire
public import Gacs.Paper.Uniform.LiveScalarMirror

/-! §19.11. Process can run the corrected decoder on its arguments without clobbering Hold, the marked continuation, the decoded result, or the stored draw. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Receiver
open Twelve Template Parity Systematic Pulse Pulse.BusRun
open scoped Classical
noncomputable section

variable {k l d i t H : ℕ} {s : Level}

open Twenty Desk Desk.Wave Desk.Wave.LocalCopy
open Systematic.Repair Systematic.ReadBack Recover.Tree

/-- A correction pulse in Process can target only the argument bank. In particular
the copy of the marked ballot uses source 54, outside the receiver's domain. -/
def Only (q : Task) :=
  ∀ u, q.pending = some u → (u.scope.number ≠ 7 ∧ u.scope.number ≠ 3 ∧ u.scope.number ≠ 4) ∧ (pending u → ∀ k, Scalar.core k → k ≠ Systematic.pin u.output)

theorem siblings {q : Task} (h : Only q) (core : Scalar.core k) :
    Warp.sibling (Scalar.selectedRow q program) (Scalar.selectedRow q Syntax.program) k := by
  unfold Scalar.selectedRow
  cases e : q.pending with
  | none => exact ⟨rfl,rfl⟩
  | some u =>
    simp only [Option.map_some,Option.getD_some]
    by_cases j : pending u
    · have free : Reserved k := by unfold Reserved; rcases core with rfl|rfl|rfl|rfl <;> omega
      have pos : 0 < k := by rcases core with rfl|rfl|rfl|rfl <;> omega
      have old : clearAt (scalarJob u (Syntax.program u).narrow) k := by
        rw [oldAt j]
        exact ⟨rfl,rfl,by simp only [Systematic.direct,Orders.act,ite_eq_right ((h _ e).2 j _ core)]⟩
      have fresh := protectedAt (h _ e).1.1 free pos old
      exact ⟨fresh.2.1.trans old.2.1.symm,fresh.2.2.trans old.2.2.symm⟩
    rw [off (h _ e).1.1 j (h _ e).1.2.1 (h _ e).1.2.2]
    exact ⟨rfl,rfl⟩

theorem silent {q : Task} (e : q.pending = none) : Only q := by
  intro _ h;rw [e] at h;contradiction

variable (w : Visit)
theorem wide (a b : Track) (z : Bool) (t : ℕ) : Only (w.payload z a b t) := by
  intro u h
  cases h
  constructor
  · change (Scope.payload (decide (w.code ≤ t))).number ≠ 7 ∧ (Scope.payload (decide (w.code ≤ t))).number ≠ 3 ∧ (Scope.payload (decide (w.code ≤ t))).number ≠ 4
    cases decide (w.code ≤ t) <;> decide
  intro j
  cases reads j

theorem marked (t : ℕ) : Only (w.comp true markedSlot resultSlot t) := by
  intro u h
  cases h
  refine ⟨(by decide : (0:ℕ) ≠ 7 ∧ (0:ℕ) ≠ 3 ∧ (0:ℕ) ≠ 4),?_⟩
  intro j
  exact False.elim ((by decide : ¬ markedSlot < 30) j.2.2.1)

theorem storing (a b t : ℕ) : Only (w.comp false a b t) := by
  intro u h
  cases h
  refine ⟨(by decide : (0:ℕ) ≠ 7 ∧ (0:ℕ) ≠ 3 ∧ (0:ℕ) ≠ 4),?_⟩
  intro j
  exact False.elim (Bool.noConfusion j.2.1)

theorem localRead (a b t : ℕ) (few : b < 4) : Only (w.comp true a (Slot.arg b) t) := by
  intro u h
  cases h
  refine ⟨(by decide : (0:ℕ) ≠ 7 ∧ (0:ℕ) ≠ 3 ∧ (0:ℕ) ≠ 4),?_⟩
  intro _ k c
  change k ≠ 2*(8+b)
  rcases c with rfl|rfl|rfl|rfl <;> omega

theorem sliced (b : Bool) (j t : ℕ) : Only (w.slice b j t) := by
  unfold Visit.slice
  dsimp only
  split_ifs <;> first | exact silent rfl | apply wide

theorem repairing (b : Bool) (t : ℕ) : Only (w.repair b t) := by
  have first (n) : Only (w.putFirst n) := by unfold Visit.putFirst;split <;> exact silent rfl
  have after (i n) : Only (w.nextSlice i n) := by unfold Visit.nextSlice;split_ifs <;> exact silent rfl
  have slide (i n) : Only (w.slide i n) := by unfold Visit.slide;split <;> exact silent rfl
  have one (i n) : Only (w.onePacket b i n) := by
    unfold Visit.onePacket
    dsimp only
    split_ifs <;> first | exact silent rfl | apply after | apply slide | apply sliced
  unfold Visit.repair
  dsimp only
  split_ifs <;> first | exact silent rfl | apply first | apply one

variable {a b : ℕ} (c : Command w.s a b)
theorem fetching (r t : ℕ) : Only (w.readBack c r t) := by
  unfold Visit.readBack
  split
  · exact silent rfl
  dsimp only
  split
  · exact silent rfl
  apply wide

theorem staging (t : ℕ) : Only (w.stage c t) := by
  unfold Visit.stage
  split
  · exact silent rfl
  split
  · exact silent rfl
  apply wide

theorem sending (t : ℕ) : Only (w.fillBank c t) := by
  have one (j : Box w.s) (n : ℕ) : Only (w.doOne c j n) := by
    unfold Visit.doOne
    dsimp only
    split
    · split <;> exact silent rfl
    split_ifs <;> exact silent rfl
  unfold Visit.fillBank
  dsimp only
  split
  · apply one
  exact silent rfl


theorem passCases (j t : ℕ) : Only (w.pass c j t) := by
  unfold Visit.pass
  dsimp only
  split
  · exact silent rfl
  split
  · exact silent rfl
  split
  next e =>
    split
    · apply marked
    apply localRead
    exact (Nat.div_lt_iff_lt_mul (Proc.codePos w)).mpr e
  split
  · apply staging
  split
  · apply sending
  split
  · apply fetching
  apply storing

theorem pastCases (t : ℕ) (l : 3*w.passCost ≤ t) : Only (w.after c t) := by
  have a (n : ℕ) : Only (w.restore c n) := by unfold Visit.restore;split <;> exact silent rfl
  have b (n : ℕ) : Only (w.displays n) := by unfold Visit.displays;split <;> exact silent rfl
  rw [Visit.after,ite_eq_right l.not_gt]
  dsimp only
  split_ifs <;> first | exact silent rfl | apply a | apply b


theorem afterOnly (t : ℕ) : Only (w.after c t) := by
  by_cases e : t < 3*w.passCost
  · rw [Visit.after,ite_eq_left e]
    apply passCases
  exact pastCases w c t (le_of_not_gt e)

end
end Gacs.Paper.Uniform.Live.Recover.Receiver

