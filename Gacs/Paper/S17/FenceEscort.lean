module

public import Gacs.Paper.S17.FenceDuty

/-! §17.2. Restrict a fence to an actual survival prefix and allow proof by held outside columns. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground)
open Gap15 (Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t b : Time}
    {r : Rims s} {f : Gap15.Fields A} {z : Issuer s A.M} {p : Portal s A.M}

open Fifteen (atCell)
open Gap15 (near viewed belonging loadAt)
open Locus
variable {j : Bool} {n m K : ℕ} {o : ℤ} {u v c : Time} {I : Set ℤ}
namespace Fence
variable (w : Fence f I o K a c b)
include w


/-- The late hypothesis is needed only up to the proposed loss.
A fence may be restricted on the right, retaining both lead times. -/
def through (end₀ : t ≤ b) : Fence f I o K a c t := by
  have whole : Interior A I a t :=
    ⟨w.ground,w.short,fun y l v u d => w.survey y l v u (d.trans end₀)⟩
  have cut : Clearing A I a t :=
    ⟨whole,fun y l => (w.margin y l).narrow le_rfl end₀⟩
  have smaller : Scan f I a t := ⟨cut,w.work,w.strict,w.germ,w.width,w.ratio,w.room⟩
  exact ⟨smaller,w.clock,w.warm,w.room',end₀.trans w.short',end₀.trans w.limit,
    fun y h => (w.checked _ h).short end₀,
    fun y h u z => w.scans y h u ⟨z.1,z.2.trans end₀⟩,
    fun y h n u z k => w.fresh y h n u z (k.trans end₀)⟩

/-- Any exterior stray actor is excluded, at every age. -/
def border (A : Scene s S D) (I : Set ℤ) (o : ℤ) (K : ℕ) (c b : Time) :=
  ∀ y, around A I K y → y ∉ I → ∀ u ∈ Set.Icc c b, ¬stray A o y u

/-- The earlier cut assumption remains sufficient. An actual
held border also suffices, with no test at a nonmember cut. -/
def pass (A : Scene s S D) (I : Set ℤ) (o : ℤ) (K : ℕ) (a c b : Time) :=
  cleanCuts A I o a b ∨ border A I o K c b

/-- In either case an outside charged old reading is impossible. -/
theorem outside (gate : pass A I o K a c b)
    (loc : chargedAt f I K x t) (out : x ∉ I) (start : c ≤ t)
    (end' : t ≤ b) (bad : stray A o x t) (old : durable (atCell A ⟨x,t⟩) 40000) :
    False := by
  rcases gate with cuts|held
  · exact w.outer cuts loc out start end' bad old
  exact held x loc.inside out t ⟨start,end'⟩ bad
end Fence

end
end Gacs.Paper.Seventeen
