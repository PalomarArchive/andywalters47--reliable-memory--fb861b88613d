module

public import Gacs.Paper.Uniform.LiveScalarOverlay

/-! §§19.10–11. All Processor requests outside the final scalar encoding windows agree with the direct systematic path at the scalar port. The actual pending request is also disjoint from both rails of Hold and the vote banks. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Scalar
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n k j r : ℕ} {y : Wave.Triple s}

open Pulse Pulse.BusRun

def Regular (q : Task) :=
  ∀ U, q.pending = some U →
    scalarJob U (Syntax.program U).narrow = scalarJob U (wires U).narrow ∧
    ∀ k, k < 16 → clearAt (scalarJob U (Syntax.program U).narrow) k

theorem silent {q : Task} (e : q.pending = none) : Regular q := by
  intro _ h;rw [e] at h;contradiction

variable (w : Visit)
theorem wide (a b : Track) (z : Bool) (t : ℕ) : Regular (w.payload z a b t) := by
  intro u h;cases h;exact ⟨rfl,fun _ _ => ⟨rfl,rfl,rfl⟩⟩

theorem localRead (a b t : ℕ) (off : 8 ≤ b) : Regular (w.comp true a b t) := by
  intro u h
  refine ⟨?_,fun _ z => decoder w _ _ _ (by omega) _ h⟩
  cases h
  let U := Need.mk w.s w.addr t .complement true (whole a) (whole b)
  change scalarJob U (Syntax.narrow U) = _
  rw [Syntax.narrow,ite_eq_left (.inl (show U.decode = true from rfl))]
  
theorem sliced (b : Bool) (j t : ℕ) : Regular (w.slice b j t) := by
  unfold Visit.slice
  dsimp only
  split_ifs <;> first | exact silent rfl | apply wide

theorem repairing (b : Bool) (t : ℕ) : Regular (w.repair b t) := by
  have first (n) : Regular (w.putFirst n) := by unfold Visit.putFirst;split <;> exact silent rfl
  have after (i n) : Regular (w.nextSlice i n) := by unfold Visit.nextSlice;split_ifs <;> exact silent rfl
  have slide (i n) : Regular (w.slide i n) := by unfold Visit.slide;split <;> exact silent rfl
  have one (i n) : Regular (w.onePacket b i n) := by
    unfold Visit.onePacket
    dsimp only
    split_ifs <;> first | exact silent rfl | apply after | apply slide | apply sliced
  unfold Visit.repair
  dsimp only
  split_ifs <;> first | exact silent rfl | apply first | apply one

variable {a b : ℕ} (c : Command w.s a b)
theorem fetching (r t : ℕ) : Regular (w.readBack c r t) := by
  unfold Visit.readBack
  split
  · exact silent rfl
  dsimp only
  split
  · exact silent rfl
  apply wide

theorem staging (t : ℕ) : Regular (w.stage c t) := by
  unfold Visit.stage
  split
  · exact silent rfl
  split
  · exact silent rfl
  apply wide

theorem sending (t : ℕ) : Regular (w.fillBank c t) := by
  have one (j : Box w.s) (n : ℕ) : Regular (w.doOne c j n) := by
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


end
end Gacs.Paper.Uniform.Live.Parity.Scalar

