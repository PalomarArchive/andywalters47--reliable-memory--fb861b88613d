module

public import Gacs.Paper.S10.Neighbours

/-! Definitions 10.7–10.12, pp.100–102. The value of Tr is
the deterministic field. The guard clean implements the stated
partiality on Bad arguments. An arbitrary total extension on
those arguments gives no legal transitions there. -/

@[expose] public section

namespace Gacs.Paper.Ten

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

variable {S D : Type} (L : Alphabet S D) (Tr : Input S → D)

def clean (u : Input S) := u.center ∉ L.bad ∧ ∀ j, u.side j ∉ L.bad

def produced (u : Input S) (s : S) := clean L u ∧ L.det s = Tr u

def allowed (s t : S) := ∃ u, u.center = s ∧ produced L Tr u t

def potential (j : Bool) (v s : S) :=
  L.present s ∧ ∃ u, u.side j = v ∧ u.center = L.vacancy.vac ∧
    u.side (!j) = L.vacancy.vac ∧ produced L Tr u s

structure Rules : Prop where
  adjacency : ∀ u v, clean L u → clean L v → u.center = v.center → u.side = v.side →
    (∀ j, L.present u.center → L.present (u.side j) → u.adjacent j = v.adjacent j) →
    Tr u = Tr v
  marked : ∀ u, clean L u → L.present u.center → Tr u ≠ L.det u.center
  latentBirth : ∀ u s, produced L Tr u s → ¬L.present u.center → L.present s → s ∈ L.latent
  latentNeighbor : ∀ u v j, clean L u → clean L v → u.center = v.center →
    u.side (!j) = v.side (!j) → u.adjacent (!j) = v.adjacent (!j) →
    u.side j ∈ L.latent → ¬L.present (v.side j) → Tr u = Tr v
  cling : ∀ u s, produced L Tr u s → L.present u.center → s = L.vacancy.vac →
    ∃ j, u.side j ≠ L.vacancy.vac ∧ u.adjacent j = false

variable {L Tr}

/-- Time marking forces every legally updated nonvacant
state to change, independently of the random bit. -/
theorem Rules.changes (h : Rules L Tr) {s t : S} (p : L.present s) (a : allowed L Tr s t) :
    t ≠ s := by
  obtain ⟨u,rfl,c,d⟩ := a
  rintro rfl
  exact h.marked u c p d.symm

/-- A potential creation into Vac can produce only a latent cell. -/
theorem Rules.newborn (h : Rules L Tr) {s v : S} {j : Bool} (p : potential L Tr j v s) :
    s ∈ L.latent := by
  obtain ⟨a,u,_,e,_,out⟩ := p
  apply h.latentBirth u s out _ a
  rw [e]
  exact fun occ => occ L.vacancy.empty

variable (L Tr) (B : ℕ) (h : History ℤ S) (x : ℤ)

def birth (σ : Time) := L.present (h x σ) ∧ ∃ s, leftValue h x σ s ∧ ¬L.present s

def creator (l σ : Time) (j : Bool) :=
  let y := shift x j B
  (∃ v, leftValue h y σ v ∧ potential L Tr j v (h x σ)) ∧
    ∀ t : Time, (σ:ℝ)-l/2 < t → t < σ+l → L.present (h y t)

def printedEmerging (l σ : Time) :=
  ∀ t : Time, (σ:ℝ)-l/2 < t → t ≤ σ → ∀ y, L.present (h y t) →
    Disjoint (Set.Ico (x-2*B) (x+3*B)) (body y B)

/-- In the literal closed-right definition an occupied newborn
would itself have to miss the neighborhood of its own body.
This excludes the printed emergence alternative. -/
theorem no_emergence {σ l : Time} (size : 0 < B) (p : 0 < l) (b : birth L h x σ) :
    ¬printedEmerging L B h x l σ := by
  intro e
  have g : (0:ℝ) < l := NNReal.coe_pos.mpr p
  exact Set.disjoint_left.mp (e σ (by linarith) le_rfl x b.1)
    (show x ∈ Set.Ico (x-2*B) (x+3*B) from ⟨by omega,by omega⟩)
    ⟨le_rfl,by omega⟩

-- For the upper application of 20.3 the
-- isolation interval ends just before the birth.
def emerging (l σ : Time) :=
  ∀ t : Time, (σ:ℝ)-l/2 < t → t < σ → ∀ y, L.present (h y t) →
    Disjoint (Set.Ico (x-2*B) (x+3*B)) (body y B)

end
end Gacs.Paper.Ten
