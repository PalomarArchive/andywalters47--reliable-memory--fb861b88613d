module

public import Gacs.Paper.Frontier.CradleTwin

/-! §14.8. A five-age envelope on every internal pair after the first purge interval. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {s : Level} {S D : Type} {A : Scene s S D}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ} {j : Bool}

theorem pairAge {x y : Cell s} (funds : funded s)
    (a : Mature x (lossJ s)) (b : Mature y (lossJ s)) (pair : siblings x y true) :
    x.age.val ≤ y.age.val+1 ∧ y.age.val ≤ x.age.val+1 := by
  have large := funds.cover
  have l := a.age
  have h := b.age
  rcases (link_facts _ _ _ pair).1 with same|edge
  · rcases same with ⟨_,g⟩|⟨_,g⟩ <;> unfold layer at g <;> omega
  rcases edge with ⟨_,g⟩|⟨_,g⟩ <;> unfold cutPair at g <;> omega

theorem skew : SkewGoal := by
  intro p δ r o a t u i funds room l h warm fin
  rw [show a+267*r.s.high = a+r.s.high+266*r.s.high by ring] at warm
  obtain ⟨v,eq⟩ := exists_add_of_le (le_add_self.trans warm.le : 266*r.s.high ≤ t)
  rw [add_comm] at eq
  have start : a+r.s.high < v := lt_of_add_lt_add_right (warm.trans_le eq.le)
  obtain ⟨w,bound,pair⟩ := l.forward funds room start eq.symm fin
  have prior := start.trans_le bound.1
  have later := bound.2.trans fin
  have span := eq.le.trans (add_le_add_left bound.1 _)
  have left := l.short funds prior bound.2 fin span
  have right := h.short funds prior bound.2 fin span
  have close := pairAge (s:=r.s) funds (l.run w prior later).1 (h.run w prior later).1 pair
  change posAge r (pitch r o i) w ≤ posAge r (pitch r o (i+1)) w+1 ∧
    posAge r (pitch r o (i+1)) w ≤ posAge r (pitch r o i) w+1 at close
  dsimp only
  omega

end
end Gacs.Paper.Frontier.Cradle.Splice

