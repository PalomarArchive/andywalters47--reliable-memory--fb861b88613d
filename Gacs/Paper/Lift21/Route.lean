module

public import Gacs.Paper.Lift21.Origin
public import Gacs.Paper.Lift21.Pursuit
public import Gacs.Paper.Amplifier.Reduction

/-! C → B → A. Theorem 3.1 from the fixed implementation, F and G and the remaining deterministic D obligations for 21.5–12. This theorem is conditional. -/

@[expose] public section

namespace Gacs.Paper.Lift21

open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section

variable {b : Bottom} {c : ℝ} (m : Trial b c) (u : Orbit b) (n : ℕ) (x : ℤ)

structure Margins (c : ℝ) (f : Layout) : Prop where
  ready : Ready f
  enough : speed * rate c f ≤ (f.a:ℝ)^2
  smallGap : wideEnough ≤ f.R

/-- The simultaneous margins used for the trial count, hole
widths and the 11.6 charges fit a single layout chosen before
the message, noise rate, or trial. -/
theorem choose_margins (hc : 1 < c) (K m₀ M : ℕ) (h : 0 < K) :
    ∃ f, Margins c f ∧ f.K = K ∧ 2*m₀ ≤ f.h ∧ 2*f.h ≤ f.a ∧ M ≤ f.R := by
  obtain ⟨f,k,d,e,g,r,s⟩ := ready_choice c hc speed (by
    have := spare_pos
    unfold speed; positivity)
    K m₀ (max M wideEnough) h
  exact ⟨f,⟨r,s,(le_max_right _ _).trans g⟩,k,d,e,(le_max_left _ _).trans g⟩

def pending : Set (Sample b) := {w | LocalInput m u n x w ∧ ¬arrived u w n x}
abbrev Plan := Schedule b n (zone b.plan n x) (rounds b.plan n) (pending m u n x)

/-- D's three physical inputs. Growth choices must agree on
matching raw prefixes, including when another legal continuation
would have behaved differently at later dates. -/
structure Development (F : ∀ k, Fields u k) : Prop where
  pursue : ∀ k y, ∃ p : Plan m u k y, Nonempty (Pursuit m u k y (F k) (pending m u k y) p)
  advance : ∀ k y w, LocalInput m u k y w → arrived u w k y → oneBody u w k y
  origins : ∀ k y w, LocalInput m u k y w → arrived u w k y → Attributed m u w k y

/-- With an arrival, the local advance, transfer of the upper
contact to the end date, and the ancestry estimate give all three
blue tests and exclude a premature upper colony. -/
theorem completed {w : Sample b} (a : Margins c b.plan)
    (e : LocalInput m u n x w) (r : arrived u w n x) (l : LocalTransport u m)
    (p : oneBody u w n x) (z : Attributed m u w n x) :
    controlled m (shown u) n w x := by
  intro y d h
  have q : inK b.plan n x y := ⟨d,by unfold big; omega⟩
  have e₁ := (l _ w e.init e.next).1
  have e₂ := control_end m u n x e e₁ p r q
  refine ⟨controlled_color u w _ e₂ (fun _ _ _ i j k =>
    (inherits m u w n x a.ready a.smallGap z q i j k).1),?_⟩
  intro v g i y₀
  have pos := (scales_pos b.plan.large (n+1)).2.2
  exact (inherits m u w n x a.ready a.smallGap z q i
    ⟨le_rfl,lt_add_of_pos_right _ (by positivity)⟩ y₀).2

variable {F : ∀ k, Fields u k}

/-- The exact alternatives needed by the two-body reserve. Decisions
on pending histories extend to all histories before applying the bound. -/
theorem trails (a : Margins c b.plan) (l : LocalTransport u m)
    (g : Development m u F) : Trails m u := by
  intro k y
  obtain ⟨p,⟨run⟩⟩ := g.pursue k y
  refine ⟨p.draws,p.apart_draws,?_⟩
  intro w e
  by_cases v : arrived u w k y
  · exact Or.inl (completed m u k y a e v l (g.advance k y w e v) (g.origins k y w e v))
  · exact Or.inr (pursued m u k y (F k) w run e ⟨e,v⟩)

/-- Link C. E supplies the guarded tests and G the same local
transport used in E. D supplies deterministic statements only.
All joint probabilities, counts and dates in 21.14 are derived. -/
theorem from_growth (hc : 1 < c) (a : Margins c b.plan)
    (l : LocalTransport u m) (g : Development m u F) (d : Copies u m) (h : Funded u m) :
    TransferCost m (shown u) :=
  transfer m u hc a.ready a.enough h (copies_pay u m d) (trails m u a l g)

/-- Consumer in the actual target chain, with the same homogeneous
rule and with the remaining F, G, D, and realization obligations
made explicit. No probability of growth is an input. -/
theorem target_of_growth (h : ∀ d : ℝ, 1 < d →
    ∃ g : Bottom, Margins d g.plan ∧ ∃ v : Orbit g, ∃ R : ∀ k, Fields v k,
    ∀ r : Trial g d, StepClean v r ∧ Copies v r ∧ LocalTransport v r ∧
      Present v r ∧ Development r v R) : SelfOrg.WideTarget := by
  apply target_of_implementation
  intro d hd
  obtain ⟨g,a,v,R,k⟩ := h d hd
  refine ⟨g,a.ready,v,fun r => (k r).1,fun r => (k r).2.1,fun r => (k r).2.2.1,
    fun r => (k r).2.2.2.1,?_⟩
  exact fun r => from_growth r v hd a (k r).2.2.1 (k r).2.2.2.2 (k r).2.1

end
end Gacs.Paper.Lift21
