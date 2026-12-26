module

public import Gacs.Paper.Frontier.ReceiptFusionGoal

/-! §19.4. If a different period lies just beyond the correction radius,
the decoder can change a differing address only towards that period. -/

@[expose] public section

namespace Gacs.Paper.Frontier.ReceiptFusion
open RS RS.Wire
open scoped Classical
noncomputable section
variable {N t n d : ℕ}

private theorem toward {K : Type} [Field K] [DecidableEq K]
    {P : Points K N} {y b : Block K N} (ok : valid P t b)
    (near : apart (t+1) y b) (i : Fin N) (diff : y i ≠ b i) :
    repair P y t i = y i ∨ repair P y t i = b i := by
  rw [repair]
  split
  next h =>
    let r := (trials P y t).min' h
    have pass : r ∈ trials P y t := Finset.min'_mem _ h
    rw [trials,Finset.mem_filter,Finset.mem_range] at pass
    let c := candidate P y r
    have good : valid P t c := fun k l => pass.2.2.2 ⟨k,l⟩
    have cap : (differences y c).card ≤ t :=
      (Finset.card_le_card (candidate_changes P y r)).trans
        (pass.2.2.1.le.trans (Nat.le_of_lt_succ pass.1))
    by_cases eq : c i = y i
    · exact Or.inl eq
    have hit : i ∈ differences y b ∩ differences y c :=
      Finset.mem_inter.mpr ⟨(differs_iff i).mpr diff,(differs_iff i).mpr (Ne.symm eq)⟩
    have pos := Finset.card_pos.mpr ⟨_,hit⟩
    have total := Finset.card_union_add_card_inter (differences y b) (differences y c)
    have sub : differences c b ⊆ differences y b ∪ differences y c := by
      intro k hk
      rw [Finset.mem_union,differs_iff,differs_iff]
      by_contra! h'
      exact (differs_iff k).mp hk (h'.2.symm.trans h'.1)
    have size : apart (2*t) c b := by
      unfold apart at near
      exact (Finset.card_le_card sub).trans (by omega)
    exact Or.inr (congrFun (separated_valid good ok size) i)
  exact Or.inl rfl

theorem towardWord (room : n+2*t+1 ≤ 2^RS.width d)
    (b : Fin n → Row d) (y : Fin (n+2*t) → Row d) (i : Fin n)
    (near : apart (t+1) y (encode t b)) (diff : y (i.castAdd (2*t)) ≠ b i) :
    decode (n:=n) (t:=t) y i = y (i.castAdd (2*t)) ∨ decode (n:=n) (t:=t) y i = b i := by
  let P := binaryPoints d room
  have word : value ∘ encode t b = transmit P (value ∘ b) := by
    funext j
    rw [encode_exact room]
    change (bits d).symm (bits d (transmit P (value ∘ b) j)) = _
    rw [Equiv.symm_apply_apply]
  have ok : valid P t (value ∘ encode t b) := by
    rw [word]
    exact transmit_valid P _
  have small : apart (t+1) (value ∘ y) (value ∘ encode t b) := by
    apply le_trans _ near
    apply Finset.card_le_card
    intro m hm
    rw [differs_iff] at hm ⊢
    exact fun e => hm (congrArg value e)
  have sy : encode t b (i.castAdd (2*t)) = b i := Fin.append_left _ _ _
  have hh : (value ∘ y) (i.castAdd (2*t)) ≠ (value ∘ encode t b) (i.castAdd (2*t)) := by
    simp only [Function.comp_apply,sy]
    exact (injective d).ne diff
  have a := toward ok small (i.castAdd (2*t)) hh
  rw [←correct_exact room] at a
  simp only [Function.comp_apply,sy] at a
  exact a.imp (fun e => injective d e) (fun e => injective d e)

end
end Gacs.Paper.Frontier.ReceiptFusion
