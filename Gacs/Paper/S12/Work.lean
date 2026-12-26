module

public import Gacs.Paper.S12.Address

/-! D12.7–12.9 and Algorithm 12.1. These are the
scheduling windows for a colony rule. Their boundaries
do not assert that a subprogram terminates in its window.
Procedures with their own guards use the original ages. -/

@[expose] public section

namespace Gacs.Paper.Twelve

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

variable (s : Level)

def retrieval (a : ℕ) := a < s.compute
def extension (a : ℕ) := 0 < a ∧ a ≤ s.compute
def computeStage (a : ℕ) := s.compute ≤ a ∧ a < s.process
def payloadStage (a : ℕ) := s.process ≤ a ∧ a < s.growing
def growth (a : ℕ) := s.growing < a ∧ a ≤ s.stop
def germExpansion (a : ℕ) := 0 < a ∧ a ≤ s.stop
def shrinking (a : ℕ) := s.stop < a ∧ a < s.U-1
def cut (a : ℕ) := a = s.U-1

variable {s}

def expanding (x : Head s) :=
  if x.kind = .germ then germExpansion s x.age
  else (∃ j, x.kind.extension j) ∧ (extension s x.age ∨ growth s x.age)

/-- The phases as printed leave an age value between
the end of the half-open payload window and the strict
start of the growth window. No action is inferred there. -/
theorem boundaries (s : Level) :
    extension s s.compute ∧ ¬ retrieval s s.compute ∧
    computeStage s s.compute ∧ payloadStage s s.process ∧
    ¬ payloadStage s s.growing ∧ ¬ growth s s.growing ∧
    growth s s.stop ∧ ¬ germExpansion s (s.U-1) := by
  obtain ⟨_,a,b,c,d,e⟩ := stages s
  simp only [extension,retrieval,computeStage,payloadStage,growth,germExpansion]
  omega

/-- The intervals of actual extension and growth are
disjoint and both end strictly before the cut. -/
theorem distinct (s : Level) (a : ℕ) :
    ¬(extension s a ∧ growth s a) ∧
    ((extension s a ∨ growth s a) → germExpansion s a ∧ ¬ cut s a) := by
  obtain ⟨_,l,b,c,d,e⟩ := stages s
  simp only [extension,growth,germExpansion,cut]
  omega

/-- In the Finish part, the endpoint conventions leave
4Q−2 ages strictly between grow-end and the cut. -/
theorem after_growth (s : Level) : s.U-1-s.stop-1 = 4*s.Q-2 := by
  unfold Level.U
  omega

inductive DoomSource
  | adapt | heal | decision | none
  deriving DecidableEq

instance : Fintype DoomSource := Fintype.ofList [.adapt,.heal,.decision,.none] (by
  intro r; cases r <;> simp)

def canWriteDoom (x : Head s) (r : DoomSource) :=
  r = .adapt ∨ r = .heal ∨ (r = .decision ∧ x.age.val = s.process)

def respectsDoom (x y : Head s) (r : DoomSource) :=
  y.kind.live → y.doomed ≠ x.doomed → canWriteDoom x r

/-- Away from the decision age, a live resulting cell
can have changed its doom flag only by Adapt or Heal,
provided the step obeys Condition 12.9. -/
theorem doom_sources {x y : Head s} {r : DoomSource} (rule : respectsDoom x y r)
    (live : y.kind.live) (ne : y.doomed ≠ x.doomed) (age : x.age.val ≠ s.process) :
    r = .adapt ∨ r = .heal := by
  have a := rule live ne
  simp only [canWriteDoom,age,and_false,or_false] at a
  exact a

def centerAddress (s : Level) : Address s :=
  ⟨center s,by
    have := (stages s).1
    simp only [center,Set.mem_Ico]
    omega⟩

def germ (x : Head s) : Head s :=
  {x with kind := .germ, addr := centerAddress s, age := ⟨0,by
    have := (stages s).2.2.2.2.2
    omega⟩, doomed := false}

/-- On a latent-to-germ start the exact address is
Q/2 as specified on p.134, the age is zero and the
original color is unchanged. -/
theorem germ_start (x : Head s) :
    (germ x).kind = .germ ∧ 2*(germ x).addr.val = (s.Q:ℤ) ∧
    (germ x).age.val = 0 ∧ (germ x).color = x.color ∧ legal (germ x) := by
  refine ⟨rfl,?_,rfl,rfl,trivial⟩
  change 2*((s.Q:ℤ)/2) = _
  obtain ⟨z,h⟩ := (divisions s).1
  omega

/-- A latent start really is in the middle of its
colony, distinct from the zero-address outline on p.118. -/
theorem germ_inner (x : Head s) (z : ℤ) : inner z (germ x) ∧ (germ x).addr.val ≠ 0 := by
  have := (germ_start x).2.1
  have := (stages s).1
  rw [inner_iff]
  unfold innerAddr
  omega

end
end Gacs.Paper.Twelve
