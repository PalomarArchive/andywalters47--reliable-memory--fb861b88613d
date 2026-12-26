module

public import Gacs.Paper.Frontier.ReceiptFusionNear

/-! §§19.4 and 20.7. A join of two padded words with one mixed
parity symbol yields a header from one of those periods, including
the exact tie. No assumptions about the decoder on out-of-radius
inputs, except what its own implementation proves. -/

@[expose] public section

namespace Gacs.Paper.Frontier.ReceiptFusion
open RS RS.Wire
open scoped Classical
noncomputable section
variable {N t n d : ℕ}

theorem seam : SeamGoal := by
  intro n t d room i a b y h
  obtain ⟨elsewhere,here,mixed⟩ := h
  let s := differences y (encode t a)
  let r := differences y (encode t b)
  let tail := Finset.univ.image (Fin.natAdd n : Fin (2*t) → Fin (n+2*t))
  have limit : tail.card ≤ 2*t := Finset.card_image_le.trans (Finset.card_fin _).le
  have sub : s ∪ r ⊆ insert (i.castAdd (2*t)) tail := by
    intro k
    induction k using Fin.addCases with
    | left j =>
      intro hit
      by_cases hij : j = i
      · exact hij ▸ Finset.mem_insert_self _ _
      obtain ⟨e,f⟩ := elsewhere _ hij
      rcases Finset.mem_union.mp hit with ka|kb
      · exact False.elim ((differs_iff _).mp ka (e.trans (Fin.append_left _ _ _).symm))
      exact False.elim ((differs_iff _).mp kb ((e.trans f).trans (Fin.append_left _ _ _).symm))
    | right j =>
      intro _
      exact Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  have small : (s ∪ r).card ≤ 2*t+1 := by
    exact (Finset.card_le_card sub).trans
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right limit 1))
  by_cases ca : apart t y (encode t a)
  · exact Or.inl (congrFun (recovers room a y ca) i)
  by_cases cb : apart t y (encode t b)
  · exact Or.inr (congrFun (recovers room b y cb) i)
  have plus := Finset.card_union_add_card_inter s r
  change (s ∩ r).card ≤ 1 at mixed
  change ¬s.card ≤ t at ca
  change ¬r.card ≤ t at cb
  have ha : apart (t+1) y (encode t a) := show s.card ≤ t+1 by omega
  have hb : apart (t+1) y (encode t b) := show r.card ≤ t+1 by omega
  have sys (w : Fin n → Row d) : encode t w (i.castAdd (2*t)) = w i :=
    Fin.append_left _ _ _
  have diff : y (i.castAdd (2*t)) ≠ a i ∨ y (i.castAdd (2*t)) ≠ b i := by
    by_contra! same
    have free : i.castAdd (2*t) ∉ s ∪ r := by
      simp only [Finset.mem_union,s,r,differs_iff,sys,same.1,same.1.symm.trans same.2]
      simp
    -- The common data position can then be omitted from the union.
    have cover : s ∪ r ⊆ tail := by
      intro k hk
      exact (Finset.mem_insert.mp (sub hk)).resolve_left (fun he => free (he ▸ hk))
    have short := (Finset.card_le_card cover).trans limit
    omega
  rcases diff with da|db
  · exact (towardWord room a y i ha da).elim
      (fun z => Or.inr (z.trans (here.resolve_left da))) Or.inl
  exact (towardWord room b y i hb db).elim
    (fun z => Or.inl (z.trans (here.resolve_right db))) Or.inr

end
end Gacs.Paper.Frontier.ReceiptFusion
