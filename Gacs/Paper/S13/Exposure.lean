module

public import Gacs.Paper.S13.Edges

/-! Lemma 13.12 for the nongerm edges. Retain the
boundary cases at both starts of expansions explicitly.
The proof considers the instant of losing a sibling,
with the surviving record otherwise unchanged. -/

@[expose] public section

namespace Gacs.Paper.Thirteen

open MeasureTheory Twelve
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {x y : Cell s} {j : Bool}

/-- A legal extension lies strictly on the indicated
side of the center. -/
theorem side_of_extension (l : valid x) (m : x.kind.extension j) :
    arm s j x.addr.val ∧ outward x j := by
  have k := l.1
  have q := (stages s).1
  rcases m with a|a <;> cases j <;>
    simp only [Twelve.legal,a,arm,outward,center,Bool.false_eq_true,ite_false,ite_true] at k ⊢ <;>
    omega

/-- A live, nongerm record strictly on an outer arm
of a colony has the arm's extension kind. -/
theorem extension_of_side (v : valid x) (l : x.kind.live) (m : x.kind ≠ .germ)
    (u : arm s j x.addr.val) : x.kind.extension j := by
  have e := v.1
  cases a : x.kind with
  | member =>
    cases j <;> simp only [Twelve.legal,a,innerAddr,arm,Bool.false_eq_true,
      ite_false,ite_true] at e u <;> omega
  | germ => exact False.elim (m a)
  | latent | vac => simp [Kind.live,a] at l
  | growth k | channel k =>
    cases k <;> cases j <;> simp [Twelve.legal,a,arm,Kind.extension] at e u ⊢ <;> omega

/-- An additional cell one step farther outward is
strictly more distant from the center. -/
theorem farther (d : y.addr.val = x.addr.val + sign (!j)) (o : outward y j) :
    outward x j ∧ ahead y x := by
  cases j <;>
    simp only [outward,sign,ahead,centerDist,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,ite_true,ite_false] at d o ⊢
  · rw [abs_of_nonpos (by omega),abs_of_nonpos (by omega)]; omega
  · rw [abs_of_nonneg (by omega),abs_of_nonneg (by omega)]; omega

/-- With the printed expansion periods a non-end
nongerm neighbor could remain protected after the loss
only at the first age of an expansion. -/
theorem propagation (vx : valid x) (vy : valid y) (p : ¬legitimate x j)
    (sib : siblings x y (!j)) (k : y.kind ≠ .germ) (e : ¬endCell j y.toHead)
    (remains : legitimate y j) :
    (x.age.val = 0 ∧ y.age.val = 1) ∨
    (x.age.val = s.growing ∧ y.age.val = s.growing+1) := by
  obtain ⟨b,f⟩ := extension_here remains e k
  simp only [expanding,ite_eq_right k,extension,growth] at f
  have u := stages s
  rcases sib.2.2.1 with a|a
  · obtain ⟨m,o⟩ := side_of_extension vy b
    have d := a.2.1
    have t : ahead y x := (farther d o).2
    have age : layer y x := a.1.elim
      (fun g => False.elim (lt_asymm g.1 t)) And.right
    have armX : arm s j x.addr.val := by
      cases j <;> simp [arm,sign] at d m ⊢ <;> omega
    have z : x.kind ≠ .germ := fun h => k (a.2.2.1.mp h)
    have w := extension_of_side vx sib.1 z armX
    have notP : ¬expanding x.toHead := fun g => p (Or.inr (Or.inl ⟨w,g⟩))
    simp only [expanding,ite_eq_right z,extension,growth,show ∃ j, x.kind.extension j from ⟨j,w⟩,
      true_and] at notP
    unfold layer at age
    omega
  · have c := a.2
    simp only [straddle,cutPair] at c
    omega

/-- Outside those two starts the surviving nongerm
does become exposed as in Lemma 13.12. -/
theorem lemma1312 {u : Ten.Input (Cell s)}
    (vx : valid x) (vy : valid u.center) (p : ¬legitimate x j)
    (sib : siblings x u.center (!j)) (lost : ¬paired u j)
    (k : u.center.kind ≠ .germ) (e : ¬endCell j u.center.toHead)
    (first : u.center.age.val ≠ 1) (second : u.center.age.val ≠ s.growing+1) :
    exposed u j := by
  refine ⟨sib.2.1,lost,fun r => ?_⟩
  rcases propagation vx vy p sib k e r with a|a
  · exact first a.2
  · exact second a.2

end
end Gacs.Paper.Thirteen
