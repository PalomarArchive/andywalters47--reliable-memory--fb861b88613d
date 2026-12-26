module

public import Gacs.Paper.S17.Obstacle

/-! Lemma 14.7 → 17.2. Use 20.4(c)'s Creating bit for the
issuing arm, a stronger creator condition than existential
potential in 10.12. The latter alone admits an unissued
latent predecessor through the isolated Birth rule. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Rob)
variable {s : Level} {S D : Type} {M : Rob S D} {h : History ℤ S}
    {x y : ℤ} {a b : Time} {j : Bool} {z : Issuer s M}

def issued (z : Issuer s M) (h : History ℤ S) (y : ℤ) (b : Time) (j : Bool) :=
  Ten.creatorAt M.L M.Tr M.B h y M.P.lower b j ∧
    ∃ v, leftValue h (Ten.shift y j M.B) b v ∧
      M.L.present v ∧ (z.fields v).creating (!j) = true

/-- The issuer lends its own color to the birth. -/
def fathered (z : Issuer s M) (h : History ℤ S) (y : ℤ) (b : Time) (j : Bool) :=
  issued z h y b j ∧ ∀ v, leftValue h (Ten.shift y j M.B) b v →
    (z.fields v).color = (z.fields (h y b)).color

def sourced (z : Issuer s M) (h : History ℤ S) (y : ℤ) (b : Time) :=
  (∃ i, fathered z h y b i) ∨ Ten.isolatedBefore M.L M.B h y b

/-- A creator is occupied at the instant of the physical birth. -/
theorem coexists (m : issued z h y b j) :
    M.L.present (h (Ten.shift y j M.B) b) := by
  exact m.1.2

/-- An obstruction near the active donor cannot arise by
isolated emergence. The clearance test fails strictly before
the birth, even for the open-end reading of 10.12. -/
theorem close_block (k : strip x M.B j y)
    (v : a < b) (m : ∀ u, a ≤ u → u < b → M.L.present (h (Ten.shift x (!j) M.B) u)) :
    ¬Ten.isolatedBefore M.L M.B h y b := by
  rintro ⟨r,rb,e⟩
  obtain ⟨u,o,q⟩ := exists_between (max_lt rb v)
  have g := (le_max_left _ _).trans_lt o
  have p := Set.disjoint_left.mp (e _ g q _ (m _ ((le_max_right _ _).trans o.le) q))
  have w := M.width
  apply p (a := Ten.shift x (!j) M.B)
  · cases j <;> simp [Ten.shift,strip] at k ⊢ <;> omega
  exact ⟨le_rfl,by omega⟩

/-- The only possible issuing arm on either side of a
blocked base is the arm across the strip from the donor. -/
theorem must_issue (r : Regular M.L.vacancy M.B h)
    (k : strip x M.B j y) (v : a < b)
    (m : ∀ u, a ≤ u → u ≤ b → M.L.present (h (Ten.shift x (!j) M.B) u))
    (e : sourced z h y b) : issued z h y b j := by
  obtain ⟨i,u,_⟩ := e.resolve_right (close_block k v fun _ l f => m _ l f.le)
  by_cases q : i = j
  · exact q ▸ u
  have t := m b v.le le_rfl
  have l := r.legal b _ _ t (coexists u)
  have h₀ := r.legal b _ _ (coexists u) t
  cases i <;> cases j <;> simp [Ten.shift,strip] at q k l h₀ <;> omega

theorem close_site (k : site x M.B j y)
    (v : a < b) (m : ∀ u, a ≤ u → u < b → M.L.present (h (Ten.shift x (!j) M.B) u)) :
    ¬Ten.isolatedBefore M.L M.B h y b := by
  rintro ⟨r,rb,e⟩
  obtain ⟨u,o,q⟩ := exists_between (max_lt rb v)
  have g := (le_max_left _ _).trans_lt o
  have p := Set.disjoint_left.mp (e _ g q _ (m _ ((le_max_right _ _).trans o.le) q))
  have w := M.width
  apply p (a := Ten.shift x (!j) M.B)
  · cases j <;> simp [Ten.shift,site,strip] at k ⊢ <;> omega
  exact ⟨le_rfl,by omega⟩

/-- At the target itself a birth of the other color cannot come from the donor either. -/
theorem must_father {c : Bool} (r : Regular M.L.vacancy M.B h)
    (k : site x M.B j y) (v : a < b)
    (m : ∀ u, a ≤ u → u ≤ b → M.L.present (h (Ten.shift x (!j) M.B) u))
    (tone : ∀ u, a ≤ u → u ≤ b → fair z c (h (Ten.shift x (!j) M.B) u))
    (wrong : y = x → ¬fair z c (h y b)) (e : sourced z h y b) : fathered z h y b j := by
  obtain ⟨i,u,dye⟩ := e.resolve_right (close_site k v fun _ l f => m _ l f.le)
  by_cases q : i = j
  · exact q ▸ ⟨u,dye⟩
  exfalso
  have t := m b v.le le_rfl
  have l := r.legal b _ _ t (coexists u)
  have h₀ := r.legal b _ _ (coexists u) t
  rcases k with e|k
  · have opp : i = !j := by cases i <;> cases j <;> simp_all
    subst opp
    subst e
    obtain ⟨_,o,lv,_⟩ := u
    have lv' := lv
    obtain ⟨g,gb,eq⟩ := lv'
    obtain ⟨w,w₀,w₁⟩ := exists_between (max_lt v gb)
    have f := tone w ((le_max_left _ _).trans w₀.le) w₁.le
    rw [eq w ((le_max_right _ _).trans_lt w₀) w₁] at f
    exact wrong rfl (f.imp id fun q => (dye _ lv).symm.trans q)
  cases i <;> cases j <;> simp [Ten.shift,strip] at q k l h₀ <;> omega

end
end Gacs.Paper.Seventeen
