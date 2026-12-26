module

public import Gacs.Paper.S14.Request

/-! The unobstructed part of Lemma 14.7. Do not
assume that potential creators or a birth exist.
Derive the former from an actual issued flag, the
latter by applying Condition 10.16(f). -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Rob Input)

variable {s : Level} {S D : Type} {M : Rob S D} {h : History ℤ S}
    {x : ℤ} {a t : Time} (F : S → Actor s) (j : Bool)

def offered (M : Rob S D) (v : S) : Input S :=
  ⟨M.L.vacancy.vac,fun i => if i = !j then v else M.L.vacancy.vac,fun _ => false⟩

def vacantRule (M : Rob S D) :=
  ∀ (u : Input S) z, u.center = M.L.vacancy.vac → Ten.produced M.L M.Tr u z →
    (F z).kind = birthKind ⟨F u.center,fun i => F ((ports M.L u).side i),
      (ports M.L u).adjacent⟩

/-- A raised request by a visible cell is enough
to be a potential creator, in the literal existential
definition, with a visible issuer. There is a clean witness with the other
port vacant and no special adjacency flags. -/
theorem potential (clean : M.L.vacancy.vac ∉ M.L.bad)
    (letter : ∀ z, M.L.present z ↔ (F z).kind ≠ .vac)
    (rule : vacantRule F M) {v : S} (seen : seenLetter M.L v)
    (q : (F v).creating j = true) :
    ∃ z, Ten.bid M.L M.Tr (!j) v z := by
  let u := offered j M v
  let z := M.L.fields.symm (false,M.Tr u)
  have r : Ten.produced M.L M.Tr u z := by
    refine ⟨⟨clean,fun i => ?_⟩,by simp [z,Ten.Alphabet.det]⟩
    by_cases c : i = !j
    · simpa [u,offered,c] using (show v ∉ M.L.bad from fun b => seen.1 (M.L.holes b))
    · simp [u,offered,c,clean]
  have a : (F u.center).kind = .vac := by
    exact by_contradiction fun k => (letter u.center).mpr k M.L.vacancy.empty
  have b : (F z).kind = .latent := by
    rw [rule u z rfl r]
    apply flagged _ a (j := !j)
    simpa [Fourteen.issue,u,ports,offered,seen]
  refine ⟨z,seen,(letter _).mpr (by rw [b]; simp),u,?_,rfl,?_,r⟩
  · simp [u,offered]
  · cases j <;> simp [u,offered]

/-- In the absence of obstacles, 29 upper periods
suffice, from arbitrary request state. The hypothesis
that the donor is continuously visible includes the
occupation tacitly used on p.132. The conclusion only
requires that the target was occupied at some time. -/
theorem unobstructed (clean : M.L.vacancy.vac ∉ M.L.bad)
    (letter : ∀ z, M.L.present z ↔ (F z).kind ≠ .vac)
    (rule : vacantRule F M) (out : issues F j M)
    (run : IntervalChecks M h x a (a+29*M.P.upper))
    (visible : ∀ b, a ≤ b → b ≤ a+29*M.P.upper → seenLetter M.L (h x b))
    (supp : Ten.clear M.L M.B M.P.upper h (Ten.shift x j M.B) (a+24*M.P.upper) true)
    (region : ∀ y, |y-Ten.shift x j M.B| ≤ 2*(M.B:ℤ) → ∀ b, a+24*M.P.upper ≤ b →
      b ≤ a+24*M.P.upper+3*M.P.upper → Ten.clear M.L M.B M.P.upper h y b true)
    (free : ∀ b, a+24*M.P.upper ≤ b → b ≤ a+29*M.P.upper →
      ∀ y, 0 < |y-Ten.shift x j M.B| → |y-Ten.shift x j M.B| < M.B →
        ¬M.L.present (h y b)) :
    ∃ b, a ≤ b ∧ b ≤ a+29*M.P.upper ∧ M.L.present (h (Ten.shift x j M.B) b) := by
  have e : a+24*M.P.upper+5*M.P.upper = a+29*M.P.upper := by ring
  by_contra! none
  apply run.passed _ _ .noBirth (by simp) supp
  refine ⟨(mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans le_add_self,
    fun b l u => none _ (le_self_add.trans l) (u.trans_eq e),?_,fun b l u =>
    free _ l (u.trans_eq e),region⟩
  refine ⟨!j,?_⟩
  intro b l u
  have up : b ≤ a+29*M.P.upper := u.trans_eq e
  have cut : IntervalChecks M h x a b :=
    ⟨run.passed,run.regular,run.finite,fun _ g z => run.occupied _ g (z.trans up),
      fun _ g z => run.checks _ g (z.trans up)⟩
  have d := asserted F j cut out (fun _ g z => none _ g (z.trans up)) l
  rw [show Ten.shift (Ten.shift x j M.B) (!j) M.B = x from by cases j <;> simp [Ten.shift]]
  exact potential F j clean letter rule (visible b (le_self_add.trans l) up) d

end
end Gacs.Paper.Fourteen
