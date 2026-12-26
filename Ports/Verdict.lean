module

public import Gacs.Paper.Uniform.LiveSwitch

/-! CLAUDE_1, 23 December 2026. §§8.6, 19.4. One decision for a whole row in spite of one strike.
Seven separate bands follow the last comparison. Bands 0 and 1 ask every cell whether any mismatch bit is set, and a cell
keeps the disjunction of its two answers. Bands 2–6 repeat the kept answer of five separated cells, one per band. The
decision is the majority of the five echoes. A strike meets at most one band and at most one of the five cells. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Verdict
open scoped Classical

/-- Two of three equal votes are not enough here: one echo can be cut off and one speaking cell can be changed. -/
def major (x : Fin 5 → Prop) : Prop := 3 ≤ (Finset.univ.filter x).card

/-- One history of the seven bands. `struck` are the damaged cells. `cut` is the first band that ends after the strike
begins; later bands start after repair. Marks and kept answers of damaged cells may change at the strike (`false` before,
`true` after). Nothing at all is assumed about the band `cut` itself. -/
structure Trace (Cell : Type) where
  struck : Cell → Prop
  cut : ℕ
  marked : Bool → Cell → Prop
  kept : Bool → Cell → Prop
  echo : Fin 5 → Cell → Prop
  speaker : Fin 5 → Cell
  alone : ∀ a b, struck (speaker a) → struck (speaker b) → a = b
  mark : ∀ x, ¬struck x → (marked false x ↔ marked true x)
  keep : ∀ x, ¬struck x → (kept false x ↔ kept true x)
  early : 1 < cut → ∀ x, (kept false x ↔ ∃ y, marked false y)
  late : cut ≤ 1 → ∀ x, ¬struck x → ∀ y, ¬struck y → marked true y → kept true x
  told : ∀ k : Fin 5, (k:ℕ)+2 ≠ cut → ∀ x, ¬struck x →
    (echo k x ↔ kept (decide (cut < (k:ℕ)+2)) (speaker k))

namespace Trace
variable {Cell : Type} (r : Trace Cell)

/-- If all but at most two of five votes agree with `p`, then so does the majority. -/
theorem settled {x : Fin 5 → Prop} {p : Prop} {a b : Fin 5} (h : ∀ k, k ≠ a → k ≠ b → (x k ↔ p)) : major x ↔ p := by
  unfold major
  have few : ({a,b} : Finset (Fin 5)).card ≤ 2 := Finset.card_le_two
  by_cases yes : p
  · simp only [yes,iff_true] at h ⊢
    have sub : (Finset.univ \ {a,b} : Finset (Fin 5)) ⊆ Finset.univ.filter x := by
      intro k hk
      simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton,not_or] at hk
      simpa using h k hk.1 hk.2
    have c := Finset.card_le_card sub
    have size := Finset.le_card_sdiff ({a,b} : Finset (Fin 5)) Finset.univ
    rw [Finset.card_univ,Fintype.card_fin] at size
    omega
  simp only [yes,iff_false] at h ⊢
  have sub : Finset.univ.filter x ⊆ ({a,b} : Finset (Fin 5)) := by
    intro k hk
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hk
    by_contra away
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at away
    exact h k away.1 away.2 hk
  have := Finset.card_le_card sub
  omega

/-- The only speaker that can be damaged. -/
theorem suspect : ∃ a, ∀ k, k ≠ a → ¬r.struck (r.speaker k) := by
  by_cases h : ∃ a, r.struck (r.speaker a)
  · obtain ⟨a,ha⟩ := h
    exact ⟨a,fun k ne hk => ne (r.alone k a hk ha)⟩
  exact ⟨0,fun k _ hk => h ⟨k,hk⟩⟩

/-- **All surviving cells take the same decision, and they refuse whenever a surviving cell has a mismatch.** -/
theorem together : ∃ no : Prop, (∀ x, ¬r.struck x → (major (fun k => r.echo k x) ↔ no)) ∧
    ((∃ y, ¬r.struck y ∧ r.marked true y) → no) := by
  obtain ⟨a,safe⟩ := r.suspect
  by_cases late : 1 < r.cut
  · -- both questions were answered before the strike, so all cells agreed then
    have all := r.early late
    refine ⟨∃ y, r.marked false y,?_,fun ⟨y,ok,m⟩ => ⟨y,(r.mark y ok).mpr m⟩⟩
    intro x ok
    by_cases mid : ∃ b : Fin 5, (b:ℕ)+2 = r.cut
    · obtain ⟨b,hb⟩ := mid
      apply settled (a:=a) (b:=b)
      intro k ka kb
      rw [r.told k (fun h => kb (Fin.ext (by omega))) x ok]
      cases decide (r.cut < (k:ℕ)+2)
      · exact all _
      exact (r.keep _ (safe k ka)).symm.trans (all _)
    apply settled (a:=a) (b:=a)
    intro k ka _
    rw [r.told k (fun h => mid ⟨k,h⟩) x ok]
    cases decide (r.cut < (k:ℕ)+2)
    · exact all _
    exact (r.keep _ (safe k ka)).symm.trans (all _)
  -- the strike came before the end of the questions, so every echo is whole
  have echoes : ∀ x, ¬r.struck x → ∀ k, r.echo k x ↔ r.kept true (r.speaker k) := by
    intro x ok k
    have := r.told k (by omega) x ok
    rwa [decide_eq_true (by omega)] at this
  refine ⟨major (fun k => r.kept true (r.speaker k)),?_,?_⟩
  · intro x ok
    rw [show (fun k => r.echo k x) = fun k => r.kept true (r.speaker k) from funext fun k => propext (echoes x ok k)]
  rintro ⟨y,ok,m⟩
  refine (settled (p:=True) (a:=a) (b:=a) ?_).mpr trivial
  intro k ka _
  rw [iff_true]
  exact r.late (by omega) _ (safe k ka) y ok m

/-- With no strike during the seven bands the decision is exact: refusal if and only if some cell has a mismatch. -/
theorem exactly (whole : 6 < r.cut) {x : Cell} (ok : ¬r.struck x) :
    major (fun k => r.echo k x) ↔ ∃ y, r.marked false y := by
  apply settled (a:=0) (b:=0)
  intro k _ _
  have top := k.isLt
  rw [r.told k (by omega) x ok,decide_eq_false (by omega)]
  exact r.early (by omega) _

end Trace
end Gacs.Paper.Frontier.Verdict
#print axioms Gacs.Paper.Frontier.Verdict.Trace.together
