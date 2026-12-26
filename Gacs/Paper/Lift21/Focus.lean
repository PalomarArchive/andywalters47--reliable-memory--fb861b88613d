module

public import Gacs.Paper.Lift21.Coins

/-! D → C, 21.11. Adjacent centers need not have disjoint W₀. Separate the actual copied bit from the larger workspace exception before forming a product. -/

@[expose] public section

namespace Gacs.Paper.Lift21

open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section

open Seven (Condition Selector filtration region covers)
variable {b : Bottom} {c : ℝ}
    (f : Layout) (n : ℕ) (x : ℤ) (a : Time)

/-- The true load of the bit itself is one site at the bottom.
Above it we use one lower observation at the colony address. -/
def lane (f : Layout) : ℕ → ℤ → Set ℤ
  | 0, x => {x}
  | k+1, x => Set.Ico (x-B f.R k) (x+2*B f.R k)

def innerPart (k : Condition Request) : Seven.Region :=
  {z | z ∈ region k.2 ∧ match k.1 with
    | .test r => z.1 ∈ lane f n r.2.1
    | _ => False}

def atSite : Seven.Region :=
  {z | z ∈ region (future f n x a) ∧ z.1 ∈ lane f n x}

/-- The three-lower-body support is narrow enough that adjacent
upper centers have disjoint primary draws, even at equal dates. -/
theorem lanes {y : ℤ} (d : (B f.R n:ℤ) ≤ |x-y|) :
    Disjoint (lane f n x) (lane f n y) := by
  cases n with
  | zero =>
    simp only [lane,Set.disjoint_singleton]
    rw [B] at d
    intro h
    have k : y = x := by simpa [eq_comm] using h
    simp [k] at d
  | succ k =>
    have l : 3*(B f.R k:ℤ) ≤ B f.R (k+1) := by
      rw [B,mul_comm (B f.R k)]
      exact_mod_cast Nat.mul_le_mul_right _
        (le_trans (by decide : 3 ≤ 23) (f.large.trans (base_factors f.large k).1))
    apply Set.disjoint_left.mpr
    rintro z ⟨l₀,r₀⟩ ⟨l₁,r₁⟩
    rcases le_abs.mp d with t|t <;> omega

variable {J : Seven.Interval} {α : Type} {q : ℕ}
    (S : Selector (filtration q) J α) (V : Seven.Region)
def mask (k : Condition α) : Condition α :=
  if region k.2 ⊆ V then k else (.killer,⟨0,0,0,0⟩)

/-- Reject a proposal at its selection date if it asks for a
rectangle outside the allowed region. This decision uses no result. -/
def trim : Selector (filtration q) J α where
  atDate := S.atDate
  choose w := mask V (S.choose w)
  stop := S.stop
  lies := S.lies
  finite := (S.finite.image (mask V)).subset fun _ h => by
    obtain ⟨w,rfl⟩ := h
    exact ⟨_,⟨w,rfl⟩,rfl⟩
  known D := S.known ((mask V) ⁻¹' D)
  future w := by
    unfold mask
    split
    · exact S.future w
    · simp [region]

/-- The masked selector always fits. -/
theorem trim_fit (w : Seven.Paths q) : region ((trim S V).choose w).2 ⊆ V := by
  change region (mask V (S.choose w)).2 ⊆ V
  unfold mask
  split
  · assumption
  · simp [region]

/-- An actual lower coin at address x lies entirely inside the
small spatial part of the enclosing upper rectangle. -/
theorem lower_inside {t : Time} (h : region (future f n x t) ⊆
    region (future f (n+1) x a)) : region (future f n x t) ⊆ atSite f (n+1) x a := by
  intro z k
  refine ⟨h k,?_⟩
  have v := Ten.in_I.mp (show z.1 ∈ Ten.I (B f.R n) x false from k.1)
  simp only [Bool.false_eq_true,ite_false] at v
  simp only [lane,Set.mem_Ico]
  omega

variable (m : Trial b c) (u : Orbit b)
def extra := ENNReal.ofReal (1/4096)

/-- The entire exception for one upper workspace fits the small
extra charge by the very same bias recursion as in the amplifier. -/
theorem small_extra (h : Ready b.plan) :
    ENNReal.ofReal (workError b.plan.R m.η n) ≤ extra := by
  have r : (64:ℝ) ≤ b.plan.R := by exact_mod_cast
    (le_trans (by decide : 64 ≤ 2*SelfOrg.cost) h.large)
  have d := (bias_tiny b.plan.large m.pos (below m) (n+1)).2
  rw [bias_step] at d
  have k := (bias_tiny b.plan.large m.pos (below m) n).1
  have f : 1/(b.plan.R:ℝ)^2 ≤ 1/4096 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  exact ENNReal.ofReal_le_ofReal (by linarith)

end
end Gacs.Paper.Lift21
