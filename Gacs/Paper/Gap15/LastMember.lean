module

public import Gacs.Paper.Gap15.Frontier

/-! G, §§15.16–17. Reduce any remaining obstruction to a physical unpaired right edge, including cut cases. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Fields A}
    {n : ℕ} {b : Boundary p n}

variable {x o : ℤ} {t : Time}

/-- A local right end that can be followed backwards in §15.17.
The address is away from the central allowance and the right end
of its colony. The adjacent physical cell is not a sibling. -/
def bare (A : Scene s S D) (o x : ℤ) (t : Time) :=
  belonging A o x t ∧ center s+(delta:ℤ) < addrAt A ⟨x,t⟩ ∧
    addrAt A ⟨x,t⟩+1 < s.Q ∧ ¬joined A (x+A.M.B) t

namespace Boundary

/-- If the opening fails, take the rightmost interloper.
It is a genuine unpaired member, with room for a next address,
and no backward path with the ordinary healing charges. -/
theorem lastMember (d : Protocol p) (h : b.Exit 0) (path : b.Moving) (w : b.Rival 0)
    (face : b.Face) (see : halo A (b.strip 0) (b.time 0) b.endTime) :
    Opening A (b.strip healSpan) b.endTime (stopAt s + splitYears) ∨
    ∃ x, inside (b.strip healSpan) x ∧ bare A (b.baseHere 0) x b.endTime ∧
      ¬b.opposing d x := by
  rcases swept d h path w face with y|⟨u,l,e,k,_⟩
  · exact Or.inl y
  have q : b.Survey 0 := h.test n le_rfl
  have pos : (0:ℤ) < s.B := by exact_mod_cast (limits s).2.1
  have start : b.baseHere 0+(center s-(delta:ℤ))*s.B ≤ b.site 0 := by
    by_contra! v
    have gap := openLeft d h path w v
    have earlier : (b.strip 0).l ≤ (b.strip healSpan).l := by simp [strip]; positivity
    have y := (gap.age u ⟨earlier.trans_lt l.1,l.2⟩ e (by rw [k]; trivial)).1
    rw [k] at y
    contradiction
  obtain ⟨x,g,last⟩ := Int.exists_greatest_of_bdd (P := b.intruder)
    ⟨b.site n,fun _ z => z.1.2.le⟩ ⟨u,l,e,k⟩
  have past := farSide start g.1.1 g.2.1
  have e₀ : baseAt A ⟨x,b.endTime⟩ = baseAt A ⟨b.site n,b.endTime⟩ := g.2.1
  have k₀ := addressBefore (show x < b.site n from g.1.2) e₀
  have k₁ : addrAt A ⟨b.site n,b.endTime⟩ < s.Q := h.inner.2
  refine Or.inr ⟨x,g.1,⟨g.2,past,by omega,?_⟩,fun z => g.1.1.not_ge (z.bound face)⟩
  unfold joined
  rw [q.width,add_sub_cancel_right]
  intro joined'
  have u₀ := last _ (onward d h w face see start g joined')
  omega

end Boundary

end
end Gacs.Paper.Gap15
