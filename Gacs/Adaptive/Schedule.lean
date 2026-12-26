module

public import Gacs.Adaptive.Capital
public import Gacs.Strong.Partition

/-! A causal order of inspection on the actual paths used in
Theorem 3.1. The plan can choose different rows and locations on
different prefixes. Queries in one simultaneous row are permitted. -/

@[expose] public section

namespace Gacs.Adaptive
open Strong MeasureTheory
noncomputable section

variable {X : Type} {q : ℕ}

/-- A decision to read site x on row n+1 may use the entire transcript
before that reading. Within a row the positions can be chosen adaptively. -/
structure Plan (X : Type) (q : ℕ) where
  time : History q → ℕ
  site : History q → X
  ordered : ∀ h b, time h ≤ time (b::h)

variable (p : Plan X q)

def cell (B : Set (Path X q)) : History q → Set (Path X q)
  | [] => B
  | b :: h => cell B h ∩ {w | w (p.time h + 1) (p.site h) = b}

variable [DecidableEq X]

/-- Already inspected positions in row n+1. -/
def seen (n : ℕ) : History q → Finset X
  | [] => ∅
  | _ :: h => if p.time h = n then insert (p.site h) (seen n h) else seen n h

def Fresh := ∀ h, p.site h ∉ seen p (p.time h) h

/-- A strictly later row has not yet been read. -/
theorem future {n : ℕ} (h : History q) (later : p.time h < n) : seen p n h = ∅ := by
  induction h with
  | nil => rfl
  | cons b h ih =>
    have lt := lt_of_le_of_lt (p.ordered h b) later
    rw [seen,ite_eq_right lt.ne,ih lt]

omit [DecidableEq X] in
/-- The event that a transcript occurs is measurable for every
measurable root, without an assumption of positive probability. -/
theorem measurable_cell {B : Set (Path X q)} (hb : MeasurableSet B) (h : History q) :
    MeasurableSet (cell p B h) := by
  induction h with
  | nil => exact hb
  | cons b h ih =>
    rw [cell]
    exact ih.inter (measurableSet_eq_fun (read_point _ _) measurable_const)

omit [DecidableEq X] in
/-- The root may be an arbitrary measurable event in the past.
Its descendants resolve only as far as the last row actually read. -/
theorem transcript {B : Set (Path X q)} (hb : Past (p.time []) B) (h : History q)
    {n : ℕ} (time : p.time h ≤ n) :
    Past (n+1) (cell p B h) := by
  induction h with
  | nil =>
    exact ⟨hb.1,fun w u eq => hb.2 w u fun m hm => eq m (by omega)⟩
  | cons b h ih =>
    have le := (p.ordered h b).trans time
    refine ⟨measurable_cell p hb.1 _,?_⟩
    intro w u eq hw
    rw [cell] at hw ⊢
    exact ⟨(ih le).2 w u eq hw.1,by
      change u (p.time h + 1) (p.site h) = b
      rw [← eq _ (by omega)]
      exact hw.2⟩

/-- Inserting an unread position into a pattern intersects with its
letter event. Previously read letters are unaffected. -/
theorem insert_output {i : X} {S : Finset X} (fresh : i ∉ S)
    (n : ℕ) (y : X → Word q) (b : Word q) :
    output n (insert i S) (Function.update y i b) =
      output n S y ∩ {w | w (n+1) i = b} := by
  ext w
  constructor
  · intro r
    refine ⟨fun x hx => ?_,?_⟩
    · have ne : x ≠ i := fun e => fresh (e ▸ hx)
      simpa [ne] using r x (Finset.mem_insert_of_mem hx)
    · simpa using r i (Finset.mem_insert_self _ _)
  · rintro ⟨d,e⟩ x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · simpa using e
    · have ne : x ≠ i := fun f => fresh (f ▸ h)
      simpa [ne] using d x h

/-- A transcript is an event in earlier rows intersected with a fixed
finite pattern on the current row. Its adaptively chosen order introduces
no extra conditioning once the transcript itself is fixed. -/
theorem factor (fresh : Fresh p) {B : Set (Path X q)} (hb : Past (p.time []) B)
    (h : History q) :
    ∃ H y, Past (p.time h) H ∧ cell p B h = H ∩ output (p.time h) (seen p (p.time h) h) y := by
  induction h with
  | nil =>
    exact ⟨B,default,hb,by simp [cell,seen,output]⟩
  | cons b h ih =>
    rcases (p.ordered h b).eq_or_lt with eq | lt
    · obtain ⟨H,y,past,e⟩ := ih
      refine ⟨H,Function.update y (p.site h) b,eq ▸ past,?_⟩
      rw [cell,e,← eq,seen,ite_eq_left rfl,insert_output (fresh h),Set.inter_assoc]
    · have past := transcript p hb h (le_refl _)
      have bnd : Past (p.time (b::h)) (cell p B (b::h)) := by
        refine ⟨measurable_cell p hb.1 _,?_⟩
        intro w u eq hw
        rw [cell] at hw ⊢
        exact ⟨past.2 w u (fun m hm => eq m (by omega)) hw.1,by
          change u (p.time h + 1) (p.site h) = b
          rw [← eq _ lt]
          exact hw.2⟩
      exact ⟨_,default,bnd,by simp [seen,lt.ne,future p h lt,output]⟩

end
end Gacs.Adaptive
