module

public import Gacs.Paper.S17.Lock

/-! Lemma 17.2 with two colors. Above the bottom an occupied cell keeps its color through every transition, so the
color is constant along an occupied interval, and it passes from the left limit into the next letter. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Rob)
variable {s : Level} {S D : Type} {M : Rob S D} {h : History ℤ S} {x : ℤ}
    {a b t : Time} {z : Issuer s M} {c : Bool}

/-- No occupied cell above the bottom changes its color. -/
def keeps (z : Issuer s M) : Prop :=
  s.n ≠ 0 → ∀ (w : Config ℤ S) x v, M.L.present (w x) → M.L.present v →
    Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B w x) v →
    (z.fields v).color = (z.fields (w x)).color

/-- The letter has the color c. At the bottom every letter counts. -/
def fair (z : Issuer s M) (c : Bool) (v : S) : Prop := s.n = 0 ∨ (z.fields v).color = c

theorem keep_left (k : keeps z) (n : s.n ≠ 0) (q : passed M h) (r : rightConstant h)
    (f : finiteSwitches h) (g : guard M h x b true) {v : S} (l : leftValue h x b v)
    (old : M.L.present v) (new : M.L.present (h x b)) :
    (z.fields (h x b)).color = (z.fields v).color := by
  by_cases e : h x b = v
  · rw [e]
  have sw : switch h x b := .inr ⟨v,l,e⟩
  obtain ⟨w,wb,lw⟩ := l
  obtain ⟨u,o,m,_⟩ := prior f (zero_le.trans_lt wb) sw
  have eq : h x u = v := by
    obtain ⟨i,y₁,y₂⟩ := exists_between (max_lt m.1 wb)
    rw [←throughout r m ((le_max_left _ _).trans y₁.le) y₂]
    exact lw i ((le_max_right _ _).trans_lt y₁) y₂
  obtain ⟨i,_,_,_,hi,pr⟩ := observation q r f o m (eq.symm ▸ old) g
  have same : h x i = v := hi.trans eq
  have pay := k n (atTime h i) x _ (by change M.L.present (h x i); rw [same]; exact old) new pr
  change _ = (z.fields (h x i)).color at pay
  rw [pay,same]

theorem keep_run (k : keeps z) (n : s.n ≠ 0) (r : IntervalChecks M h x a t) (l : a ≤ t) :
    (z.fields (h x t)).color = (z.fields (h x a)).color := by
  by_contra e
  obtain ⟨b,ab,bt,sw,ne,y⟩ := firstExit r.regular r.finite (x := x)
    (P := fun v => (z.fields v).color = (z.fields (h x a)).color) l rfl e
  obtain ⟨u,_,m,_⟩ := prior r.finite (zero_le.trans_lt ab) sw
  obtain ⟨w,y₁,y₂⟩ := exists_between (max_lt ab m.1)
  have lv : leftValue h x b (h x u) := ⟨u,m.1,fun _ p₀ p₁ => throughout r.regular m p₀.le p₁⟩
  have hw := throughout r.regular m ((le_max_right _ _).trans y₁.le) y₂
  have aw := (le_max_left a u).trans y₁.le
  have old := r.occupied w aw (y₂.le.trans bt)
  have same := y w aw y₂
  rw [hw] at old same
  exact ne ((keep_left k n r.passed r.regular r.finite (r.checks b ab.le bt) lv old
    (r.occupied b ab.le bt)).trans same)

theorem fair_run (k : keeps z) (r : IntervalChecks M h x a t) (l : a ≤ t) (f : fair z c (h x a)) :
    fair z c (h x t) := by
  by_cases n : s.n = 0
  · exact .inl n
  exact .inr ((keep_run k n r l).trans (f.resolve_left n))

/-- Two cells of the color c fit. At the bottom a dormant cell fits everything. -/
theorem fair_fits (z : Issuer s M) {u v : S} (pu : M.L.present u) (pv : M.L.present v)
    (low : s.n = 0 → (z.fields u).kind = .latent) (f : fair z c u) (g : fair z c v) : M.L.fits u v := by
  apply z.fitting u v pu pv
  rcases f with n|f
  · exact .inr ⟨n,low n⟩
  rcases g with n|g
  · exact .inr ⟨n,low n⟩
  exact .inl (f.trans g.symm)

theorem fits_fair (up : s.n ≠ 0) {u v : S} (e : M.L.fits u v) (g : fair z c v) : fair z c u :=
  g.imp id fun g => (z.strict up u v e).trans g

theorem fits_back (up : s.n ≠ 0) {u v : S} (e : M.L.fits u v) (g : fair z c u) : fair z c v :=
  g.imp id fun g => (z.strict up u v e).symm.trans g

/-- A letter which takes its color from itself or from an adjacent cell keeps it above the bottom. -/
theorem keep_of (z : Issuer s M) (e : ∀ (w : Config ℤ S) x v, M.L.present (w x) → M.L.present v →
    Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B w x) v →
    (z.fields v).color = (z.fields (w x)).color ∨ ∃ b, (view M.L z.fields M.B w x).adjacent b = true ∧
      (z.fields v).color = ((view M.L z.fields M.B w x).side b).color) : keeps z := by
  intro up w x v a b q
  rcases e w x v a b q with e|⟨b,on,e⟩
  · exact e
  rw [e,(location M.L z.fields on).2.2]
  exact (z.strict up _ _ (location_fits M.L z.fields on)).symm

end
end Gacs.Paper.Seventeen
