module

public import Gacs.Paper.S21.Terminal

/-! Consumer A, the reviewed Strong.Target.
The alphabet, marked deterministic rule,
output bit, and two uniform latent starts
are chosen before messages, matrices and
observation times. No existence of a
working rule is presumed here. -/

@[expose] public section

namespace Gacs.Paper.SelfOrg

open MeasureTheory Eleven
open scoped Classical ENNReal
noncomputable section

open Strong (Table Word Near Runs read line)
open Seven (Paths fair MarkedRule timeMark)

structure Bottom where
  plan : Layout
  q : ℕ
  tr : MarkedRule q
  marked : timeMark tr
  color : Strong.Field (q+1) 1
  latent : Set (Word (q+1))
  init : Word 1 → Word (q+1)
  sleeps : ∀ j, init j ∈ latent
  initial : ∀ j, read color (init j) = j

/-- Physical cells fit if they have one color. No cell of the bottom can be erased, so a latent cell fits everything
there and takes the color of its donor. -/
def Bottom.fit (b : Bottom) (x y : Word (b.q+1)) : Prop :=
  (x ∈ b.latent ∨ y ∈ b.latent) ∨ read b.color x = read b.color y

variable (b : Bottom) (c : ℝ)

def wrong (s : Word 1) (x : ℤ) (t : ℕ) : Set (Paths (b.q+1)) :=
  {w | read b.color (w t x) ≠ s}

def LastEstimates := ∀ (s : Word 1) (η : ℝ), 0 < η → η ≤ limit c b.plan →
  ∀ q : ℝ, 0 < q → q ≤ 1 →
  ∀ P : Seven.Wide.Noise (b.q+1), Seven.Nearby b.tr P (q*η^2) →
    ∀ μ : Measure (Paths (b.q+1)), Strong.Rectangles line P.table (b.init s) P.rate μ →
      ∀ x t n, Cutoff b.plan n t →
        ∃ F Y, Transfer μ b.plan c η q n (wrong b s x t) F Y

/-- The four last estimates imply
the precise fixed-rule statement with
matrix perturbations, from both uniform
starts. Existence of a path law is
supplied for every such matrix. -/
theorem remembers (hc : 1 < c) (hf : Ready b.plan) (h : LastEstimates b c) :
    Strong.Wider line (fair b.tr) b.color c := by
  obtain ⟨p,l,u,_⟩ := limit_bounds c b.plan
  refine ⟨2*constant c b.plan/limit c b.plan,(limit c b.plan)^2,
    by positivity,by positivity,pow_le_one₀ l.le u,?_⟩
  intro s
  refine ⟨b.init s,b.initial s,?_⟩
  intro ε e r μ m x t v
  have := m.1
  obtain ⟨n,k⟩ := cutoff b.plan t v
  obtain ⟨pos,unit,amount,_⟩ := startupExit c b.plan hc hf ε e r
  let P : Seven.Wide.Noise (b.q+1) := ⟨fair b.tr,ε,e.le⟩
  have near : Seven.Nearby b.tr P ((ε / (limit c b.plan)^2)*(limit c b.plan)^2) :=
    ⟨rfl,amount.ge⟩
  obtain ⟨F,Y,a⟩ := h s (limit c b.plan) l le_rfl _ pos unit P near μ m x t n k
  exact accuracy μ b.plan c n hc hf e r k a

/-- Theorem 3.1 on the line, with every law that meets the rectangle bounds. -/
def WideTarget : Prop :=
  ∀ c : ℝ, 1 < c → ∃ (q d : ℕ) (P : Table q) (F : Strong.Field q d), Strong.Wider line P F c

theorem wide_of_last (h : ∀ c : ℝ, 1 < c →
    ∃ B : Bottom, Ready B.plan ∧ LastEstimates B c) : WideTarget := by
  intro x p
  obtain ⟨B,hf,m⟩ := h x p
  exact ⟨B.q+1,1,fair B.tr,B.color,remembers B x p hf m⟩

/-- The statement for fixed tables follows. -/
theorem target_of_last (h : ∀ c : ℝ, 1 < c →
    ∃ B : Bottom, Ready B.plan ∧ LastEstimates B c) : Strong.Target := by
  intro x p
  obtain ⟨q,d,P,F,w⟩ := wide_of_last h x p
  exact ⟨q,d,P,F,Strong.wider_suffices w⟩

end
end Gacs.Paper.SelfOrg
