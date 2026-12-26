module

public import Gacs.Paper.S14.Observation

/-! Nongerm case of D14.5, Lemma 14.6 and the
observation part of 14.18, with the precise lag of
10.16(e). The caller and local animation assignment
remain explicit until the subsequent algorithms. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Rob Input)

variable {s : Level} {u : Input (Actor s)} {c : Cell s}
    {caller : Bool → Kind → Prop} {j : Bool}

/-- For calls gated by (14.1) the possible
animation parent is unique without any tie breaker.
Both hypotheses about occupied donors follow from
the two attempted explanations. -/
theorem winner (req : ∀ i k, caller i k → nonGermLess u i)
    (a : explains u c caller j) : parent u c caller j := by
  apply sole_parent _ _ _ _ a
  intro m
  have i := a.2.2.2.1.2.1.1
  have j' := m.2.2.2.1.2.1.1
  have b := req _ _ a.1
  have d := req _ _ m.1
  cases j
  · exact unique_winner u i j' ⟨b,d⟩
  · exact unique_winner u j' i ⟨d,b⟩

/-- An eligible local update with the specified
fields does explain its own output. -/
theorem explains_write (k : Kind) (i : Address s) (h : caller j k)
    (a : adapt u j = .animate) (r : (u.side j).addr.val = i.val + sign j)
    (d : compatible (u.side j).toCell j k) :
    parent u (animate u.center.toCell (u.side j).toCell k i)
      (fun m z => caller m z ∧ nonGermLess u m) j ↔ nonGermLess u j := by
  exact ⟨fun g => g.1.1.2,fun w =>
    winner (fun _ _ y => y.2) ⟨⟨h,w⟩,a,r,d,rfl⟩⟩

variable {S D : Type} {M : Rob S D} {h : History ℤ S} {x : ℤ} {a v : Time}
    (F : S → Actor s) (can : Input (Actor s) → Bool → Kind → Prop)

/-- The eligibility test is a parameter. The ordinary §14.6
chain below uses (14.1). The physical boundary case uses
the first-position exception proved in Arm. -/
def doesAdapt (u : Input (Actor s)) (c : Cell s)
    (allowed : Input (Actor s) → Bool → Prop := nonGermLess) :=
  ∃ j k i, can u j k ∧ allowed u j ∧ adapt u j = .animate ∧
    (u.side j).addr.val = i.val + sign j ∧ compatible (u.side j).toCell j k ∧
    c = animate u.center.toCell (u.side j).toCell k i

def projects (M : Rob S D) (allowed : Input (Actor s) → Bool → Prop := nonGermLess) :=
  ∀ (w : Config ℤ S) x z,
    Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B w x) z →
    (F (w x)).kind = .latent → (F z).kind.live → (F z).kind ≠ .germ →
      doesAdapt can (view M.L F M.B w x) (F z).toCell allowed

/-- A latent-to-live nongerm switch whose local
rule implements the assignment yields a real adjacent
parent with the same age and color, the proper flag
and no death announcement at the actual read. It
gives the quarter-period lag, with explicit test
support. No persistence is inferred past the read. -/
theorem read_parent (p : passed M h) (r : rightConstant h) (f : finiteSwitches h)
    (b : switch h x a) (d : Seven.nextSwitch h x a v)
    (e : M.L.present (h x a)) (l : (F (h x a)).kind = .latent)
    (o : (F (h x v)).kind.live) (m : (F (h x v)).kind ≠ .germ)
    (g : guard M h x v true) (rule : projects F can M) :
    ∃ t j, a < t ∧ t+M.P.lower/4 ≤ v ∧ v < t+M.P.upper ∧
      let z := Ten.shift x j M.B
      let y := F (h z t)
      let child := (F (h x v)).toCell
      seenLetter M.L (h z t) ∧ siblings child y.toCell j ∧
      child.age = y.age ∧ child.color = y.color ∧
      y.dying.self = false ∧ y.creating (!j) = true := by
  obtain ⟨t,w,i,k,hx,c⟩ := observation p r f b d e g
  have l' : (F (atTime h t x)).kind = .latent := by simpa [atTime,hx]
  obtain ⟨j,z,q,b₀,b₁,b₂,b₃,b₄,y⟩ := rule _ _ _ c l' o m
  have n := (explains_write z q b₀ b₂ b₃ b₄).mpr b₁
  rw [← y] at n
  exact ⟨t,j,w,i,k,parent_site _ _ n⟩

end
end Gacs.Paper.Fourteen
