module

public import Gacs.Paper.S17.BandLink

/-! G → F, narrow legal guard to the two alternatives actually needed for a conflict under 19.5. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

/-- The absence of Damage* in the band of Lemma 16.1,
with the next three lower dwells for its final tests. -/
def widePast (s : Level) (L : Layer) (h : History ℤ L.S) (x : ℤ) (v : Time) :=
  ∀ z, Nineteen.tested s x z → ∀ t, t ≤ v+3*s.high → v < t+Gap15.attribSpan s →
    ¬marked s L h z t

namespace Overlap

variable (e : Overlap r h)

def directCore (x : ℤ) (a : Time) :=
  (x = e.left ∨ x = e.other) ∧ guarded r h x a false ∧
  a < e.now+Nineteen.lookback s ∧ e.now ≤ a+2*s.next.high

/-- A direct legal test is used only at one of these two origins. -/
theorem extractCore : ∃ x a, e.directCore x a := by
  rcases e.watched with ⟨a,c,l,m⟩|⟨a,c,l,m⟩
  · exact ⟨_,a,Or.inl rfl,c,l,m⟩
  exact ⟨_,a,Or.inr rfl,c,l,m⟩

/-- Any damage in that core entails the two full-space
upper-clear strips of Lemma 16.1, even on the other side. -/
theorem expands_core (funds : Gap15.funded s) (core : e.directCore x a)
    (hit : ¬Ten.clear L.L s.next.B s.next.high h x a false) :
    widePast s L h e.left e.old ∧ widePast s L h e.other e.later := by
  obtain ⟨side,clear,beg,late⟩ := core
  have near₀ : |e.left-x| < (s.next.B:ℤ) ∧ |e.other-x| < (s.next.B:ℤ) := by
    have d := (limits s.next).2.1
    rcases side with rfl|rfl
    · exact ⟨by simpa using d,e.distance⟩
    exact ⟨by rw [abs_sub_comm]; exact e.distance,by simpa using d⟩
  constructor
  · exact fun _ test _ t v => expands clear hit near₀.1 test
      (history_inside funds beg late e.recent (e.order.le.trans e.before) t v)
  exact fun _ test _ t v => expands clear hit near₀.2 test
    (history_inside funds beg late
      (e.recent.trans (add_lt_add_left e.order _)) e.before t v)

/-- If either wide attribution test fails there was no lower
damage anywhere in the protected direct test. -/
theorem alternative (funds : Gap15.funded s) :
    (widePast s L h e.left e.old ∧ widePast s L h e.other e.later) ∨
    ∃ x a, e.directCore x a ∧ Ten.clear L.L s.next.B s.next.high h x a false := by
  obtain ⟨x,a,b⟩ := e.extractCore
  by_cases hit : Ten.clear L.L s.next.B s.next.high h x a false
  · exact Or.inr ⟨x,a,b,hit⟩
  exact Or.inl (e.expands_core funds b hit)

end Overlap

end
end Gacs.Paper.Frontier
