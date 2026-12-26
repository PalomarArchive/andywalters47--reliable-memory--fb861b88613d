module

public import Gacs.Paper.Uniform.LiveProduct

/-! §19.5. A passing trial re-encodes within four positions. On failure the raw information is retained, so only the eight consecutive check positions can change. Both satisfy the four-pair acceptance test. This is not eight-error correction. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover
open Gacs.Strong (Word)
open RS
noncomputable section
open scoped Classical
set_option synthInstance.maxSize 1024

variable {K : Type} [DecidableEq K] {n N : ℕ}

theorem sparse {a b : Block K N} (near : apart 4 a b) :
    burst 2 4 a b := by
  classical
  let d := differences a b
  have u : d.card ≤ 4 := near
  let left (j : Fin 4) := if h : j.val < d.card then ((RS.index d ⟨j,h⟩).val).val else 0
  refine ⟨left,?_⟩
  intro i e
  let here : ↥d := ⟨i,(differs_iff i).mpr e⟩
  let k := (RS.index d).symm here
  have p : left (Fin.castLE u k) = i.val := by
    dsimp only [left,Fin.val_castLE]
    rw [dite_eq_left k.isLt]
    exact congrArg (fun j : ↥d => j.val.val) ((RS.index d).apply_symm_apply here)
  exact ⟨Fin.castLE u k,by rw [p];omega⟩

theorem tail {a b : Block K (n+2*4)} (eq : takeInfo 4 a = takeInfo 4 b) :
    apart (2*4) a b ∧ burst 2 4 a b := by
  have high (i : Fin (n+2*4)) (diff : a i ≠ b i) : n ≤ i.val := by
    by_contra! h
    exact diff (congrFun eq ⟨i,h⟩)
  have sub : differences a b ⊆ Finset.univ.image (Fin.natAdd n : Fin (2*4) → _) := by
    intro i p
    have bnd := high i ((differs_iff i).mp p)
    refine Finset.mem_image.mpr ⟨⟨i.val-n,by omega⟩,Finset.mem_univ _,?_⟩
    apply Fin.ext
    simp only [Fin.val_natAdd]
    omega
  refine ⟨(Finset.card_le_card sub).trans (Finset.card_image_le.trans (by simp)),fun j => n+2*j.val,?_⟩
  intro i p
  have bnd := high i p
  exact ⟨⟨(i.val-n)/2,by omega⟩,by dsimp only;omega⟩

theorem accepts [Field K] (P : Points K (n+2*4)) (y : Block K (n+2*4)) :
    burst 2 4 y (transmit P (takeInfo 4 (repair P y 4))) := by
  rw [repair]
  split
  next h =>
    let r := (trials P y 4).min' h
    have m : r ∈ trials P y 4 := Finset.min'_mem _ h
    rw [trials,Finset.mem_filter,Finset.mem_range] at m
    have good : valid P 4 (candidate P y r) := fun j b => m.2.2.2 ⟨j,b⟩
    have close : apart 4 y (candidate P y r) :=
      (Finset.card_le_card (candidate_changes P y r)).trans
        (m.2.2.1.le.trans (Nat.le_of_lt_succ m.1))
    have p := separated_valid (transmit_valid P (takeInfo 4 (candidate P y r))) good
      (tail (systematic P (takeInfo 4 (candidate P y r)))).1
    rw [p]
    exact sparse close
  exact (tail (systematic P (takeInfo 4 y)).symm).2

end
end Gacs.Paper.Uniform.Live.Recover

