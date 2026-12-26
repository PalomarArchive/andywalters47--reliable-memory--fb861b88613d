module

public import Cont.Account

/-! The number of gaps of a row. No ordinary event raises it, and a gap which closes lowers it. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Erosion
open scoped Classical
noncomputable section

variable {Q : ℤ} {a c : Field} {hr hl : ℤ → Prop} {i j k : ℤ}

def cells (Q : ℤ) (a : Field) : Finset ℤ := (Finset.Ico 0 Q).filter fun i => a.cell i ≠ none
def links (Q : ℤ) (a : Field) : Finset ℤ := (Finset.Ico 0 Q).filter fun i => a.link i

/-- Cells at both ends of their links, inside the row. -/
structure Tidy (Q : ℤ) (a : Field) : Prop where
  low : ∀ i, a.cell i ≠ none → 0 ≤ i
  high : ∀ i, a.cell i ≠ none → i < Q
  left : ∀ i, a.link i → a.cell i ≠ none
  right : ∀ i, a.link i → a.cell (i+1) ≠ none
  gave : ∀ i, a.gave i → a.cell i ≠ none ∧ a.cell (i+1) ≠ none
  took : ∀ i, a.took i → a.cell i ≠ none ∧ a.cell (i+1) ≠ none

theorem Tidy.flip (h : Tidy Q a) : Tidy Q (a.flip Q) := by
  have on (i : ℤ) : (a.flip Q).cell i ≠ none ↔ a.cell (Q-1-i) ≠ none := by simp [Field.flip]
  have e (i : ℤ) : Q-1-(i+1) = Q-2-i := by ring
  have e' (i : ℤ) : Q-2-i+1 = Q-1-i := by ring
  refine ⟨fun i o => ?_,fun i o => ?_,fun i o => ?_,fun i o => ?_,fun i o => ?_,fun i o => ?_⟩
  · have := h.high _ ((on i).mp o); omega
  · have := h.low _ ((on i).mp o); omega
  · rw [on,←e']; exact h.right _ o
  · rw [on,e]; exact h.left _ o
  · rw [on,on,e,←e' i]; exact (h.took _ o).symm
  · rw [on,on,e,←e' i]; exact (h.gave _ o).symm

theorem mem_cells (h : Tidy Q a) : i ∈ cells Q a ↔ a.cell i ≠ none := by
  simp only [cells,Finset.mem_filter,Finset.mem_Ico]
  exact ⟨And.right,fun q => ⟨⟨h.low i q,h.high i q⟩,q⟩⟩

theorem mem_links (h : Tidy Q a) : i ∈ links Q a ↔ a.link i := by
  simp only [links,Finset.mem_filter,Finset.mem_Ico]
  exact ⟨And.right,fun q => ⟨⟨h.low i (h.left i q),h.high i (h.left i q)⟩,q⟩⟩

/-- Pieces are cells minus links, for each row with sound links. -/
theorem pieces_eq {b : Row} (h : Sound Q b) :
    pieces b Q+((Finset.Ico 0 Q).filter fun i => b.link i).card = ((Finset.Ico 0 Q).filter fun i => b.cell i ≠ none).card := by
  have e : ((Finset.Ico 0 Q).filter fun i => b.link i).card =
      ((Finset.Ico 0 Q).filter fun i => b.cell i ≠ none ∧ b.link (i-1)).card := by
    refine Finset.card_bij (fun i _ => i+1) (fun i hi => ?_) (fun i _ j _ q => by simpa using q) fun i hi => ?_
    · simp only [Finset.mem_filter,Finset.mem_Ico] at hi ⊢
      have on := h.right i hi.2
      exact ⟨⟨h.low _ on,h.high _ on⟩,on,by simpa using hi.2⟩
    · simp only [Finset.mem_filter,Finset.mem_Ico] at hi ⊢
      have on := h.left _ hi.2.2
      exact ⟨i-1,⟨⟨h.low _ on,h.high _ on⟩,hi.2.2⟩,by ring⟩
  rw [e,←Finset.card_filter_add_card_filter_not (s := (Finset.Ico 0 Q).filter fun i => b.cell i ≠ none) (fun i => b.link (i-1)),
    Finset.filter_filter,Finset.filter_filter,add_comm]
  rfl

/-- The empty true ends. -/
def ends (Q : ℤ) (a : Field) : ℕ := (if a.cell 0 = none then 1 else 0)+(if a.cell (Q-1) = none then 1 else 0)

/-- Two more than the number of gaps, plus the cells minus the links. -/
def gaps (Q : ℤ) (a : Field) : ℤ := ((cells Q a).card:ℤ)-(links Q a).card+ends Q a

/-- The two parts at a gap have all pieces together. -/
theorem split_pieces (h : Tidy Q a) (load : ∀ i z, a.cell i = some z → z.lev ≤ top) (br : ¬a.link i) :
    (pieces (part a i) Q:ℤ)+pieces (part (a.flip Q) (Q-2-i)) Q = (cells Q a).card-(links Q a).card := by
  have sv : Sound Q a.view := ⟨fun i o => h.low i (view_on.mp o),fun i o => h.high i (view_on.mp o),
    fun i o => view_on.mpr (h.left i o),fun i o => view_on.mpr (h.right i o),fun i z o => by
      simp only [Field.view,Option.map_eq_some_iff] at o
      obtain ⟨w,p,rfl⟩ := o; exact load i w p⟩
  have p1 := pieces_eq (b := part a i) (upto_sound sv)
  have p2 := pieces_eq (b := part (a.flip Q) (Q-2-i)) (upto_sound (flip_view_sound sv))
  have c1 : ((Finset.Ico 0 Q).filter fun k => (part a i).cell k ≠ none) = (cells Q a).filter fun k => k ≤ i := by
    ext k
    rw [Finset.mem_filter,part_on,Finset.mem_filter,mem_cells h,Finset.mem_Ico]
    exact ⟨fun q => ⟨q.2.2,q.2.1⟩,fun q => ⟨⟨h.low k q.1,h.high k q.1⟩,q.2,q.1⟩⟩
  have l1 : ((Finset.Ico 0 Q).filter fun k => (part a i).link k) = (links Q a).filter fun k => k ≤ i := by
    ext k
    rw [Finset.mem_filter,part_link,Finset.mem_filter,mem_links h,Finset.mem_Ico]
    refine ⟨fun q => ⟨q.2.1,by omega⟩,fun q => ⟨⟨h.low k (h.left k q.1),h.high k (h.left k q.1)⟩,q.1,?_⟩⟩
    rcases q.2.lt_or_eq with g|rfl
    · exact g
    · exact absurd q.1 br
  have c2 : ((Finset.Ico 0 Q).filter fun k => (part (a.flip Q) (Q-2-i)).cell k ≠ none).card =
      ((cells Q a).filter fun k => ¬k ≤ i).card := by
    refine Finset.card_bij (fun k _ => Q-1-k) (fun k hk => ?_) (fun k _ m _ q => by have : Q-1-k = Q-1-m := q; omega) fun k hk => ?_
    · rw [Finset.mem_filter,part_on] at hk
      rw [Finset.mem_filter,mem_cells h]
      exact ⟨by simpa [Field.flip] using hk.2.2,by omega⟩
    · rw [Finset.mem_filter,mem_cells h] at hk
      have := h.low k hk.1; have := h.high k hk.1
      refine ⟨Q-1-k,?_,by ring⟩
      rw [Finset.mem_filter,part_on,Finset.mem_Ico]
      exact ⟨⟨by omega,by omega⟩,by omega,by simpa [Field.flip] using hk.1⟩
  have l2 : ((Finset.Ico 0 Q).filter fun k => (part (a.flip Q) (Q-2-i)).link k).card =
      ((links Q a).filter fun k => ¬k ≤ i).card := by
    refine Finset.card_bij (fun k _ => Q-2-k) (fun k hk => ?_) (fun k _ m _ q => by have : Q-2-k = Q-2-m := q; omega) fun k hk => ?_
    · rw [Finset.mem_filter,part_link] at hk
      rw [Finset.mem_filter,mem_links h]
      exact ⟨hk.2.1,by omega⟩
    · rw [Finset.mem_filter,mem_links h] at hk
      have := h.low k (h.left k hk.1); have := h.high _ (h.right k hk.1)
      refine ⟨Q-2-k,?_,by ring⟩
      rw [Finset.mem_filter,part_link,Finset.mem_Ico]
      exact ⟨⟨by omega,by omega⟩,by simpa only [Field.flip,show Q-2-(Q-2-k) = k by ring] using hk.1,by omega⟩
  rw [c1,l1] at p1
  rw [c2,l2] at p2
  have := Finset.card_filter_add_card_filter_not (s := cells Q a) (fun k => k ≤ i)
  have := Finset.card_filter_add_card_filter_not (s := links Q a) (fun k => k ≤ i)
  omega

end
end Gacs.Paper.SteadyBirth.Erosion
