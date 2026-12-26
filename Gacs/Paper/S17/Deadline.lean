module

public import Gacs.Paper.S17.First

/-! Lemma 17.2 for §20.2. A domain at the fixed deadline, with
both directions of the actual seam, mixed delayed reads, wrap,
old marks still in flight and ordinary post-healing age writes. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Rob)
variable {s : Level} {S D : Type} {M : Rob S D} {h : History ℤ S}
    {v w : Beam s} {j : Bool} {a H L n : ℕ} {x y : ℕ → Marked s} {u b : ℕ → ℤ}

structure Hearing (x y : ℕ → Marked s) (u b : ℕ → ℤ) (j : Bool) (L n : ℕ) : Prop where
  left : Heard x y u b j L n
  right : Heard y x b u (!j) L n

def atFace (v w : Beam s) (L n : ℕ) :=
  Hearing (faceCell v) (faceCell w) (faceAge v) (faceAge w) v.toward L n

/-- The seam is still a sibling edge on the deadline row, even
when one correction was issued before the first contact. -/
theorem seam_deadline (p : Worksite v w M h a H n) (q : Anchorage v w) (g : atFace v w L n) :
    joinedAt v w n := by
  have r := log_of_worksite p
  obtain ⟨k,d,z,e⟩ := first_contact r q p.enough.1 p.enough.2
  obtain ⟨f,t⟩ := sign_before r d z
  have y := join_order g.left g.right d f e
  have u := join_order g.right (by rw [Bool.not_not]; exact g.left) d t (reverse_link e)
  exact adjacent (p.meet n le_rfl) (represents_line v n 0) (represents_line w n 0)
    (after_meeting y u n d le_rfl)

def oldEdge (c : ℕ → ℕ → Cell s) (L n i : ℕ) :=
  ∃ (x y : ℕ → Marked s) (u b : ℕ → ℤ), Hearing x y u b true L n ∧
    (∀ t, t ≤ n → c t i = (x t).toCell ∧ c t (i+1) = (y t).toCell) ∧
    linked (levels x u 0) (levels y b 0)

def brokenEdge (c : ℕ → ℕ → Cell s) (M : Rob S D) (h : History ℤ S)
    (a H L n i : ℕ) := ∃ v w : Beam s, Worksite v w M h a H n ∧ Nonempty (Anchorage v w) ∧
      atFace v w L n ∧ (∀ t, t ≤ n →
        (v.toward = true ∧ c t i = (v.cell t 0).toCell ∧ c t (i+1) = (w.cell t 0).toCell) ∨
        (v.toward = false ∧ c t i = (w.cell t 0).toCell ∧ c t (i+1) = (v.cell t 0).toCell))

structure Contiguous (c : ℕ → ℕ → Cell s) (M : Rob S D) (h : History ℤ S)
    (a H L n : ℕ) : Prop where
  placed : ∀ i, i < s.Q → (c n i).kind = .member ∧ (c n i).addr.val = i
  runs : ∀ i, i+1 < s.Q → oldEdge c L n i ∨ brokenEdge c M h a H L n i

/-- Given occupation, alignment, the registered local orders,
and the pre-contact service and anchor hypotheses, the entire
colony is a member domain exactly at the common deadline. -/
theorem recovered {c : ℕ → ℕ → Cell s} (p : Contiguous c M h a H L n) :
    Thirteen.full (c n) ∧ ∀ i, i < s.Q → (c n i).kind = .member := by
  refine ⟨⟨⟨?_,?_⟩,?_⟩,fun i l => (p.placed i l).1⟩
  · intro i l
    simp [(p.placed i l).1,Kind.live]
  · intro i l
    rcases p.runs i l with ⟨x,y,u,b,f,t,z⟩|⟨v,w,q,⟨r⟩,g,d⟩
    · rw [(t n le_rfl).1,(t n le_rfl).2]
      exact preserved f.left f.right z le_rfl
    have j := seam_deadline q r g
    unfold joinedAt at j
    rcases d n le_rfl with ⟨e,f,b⟩|⟨e,f,b⟩
    · rw [f,b,← e]
      exact j
    rw [f,b]
    rw [e] at j
    exact swap _ _ _ j
  intro i l
  rw [index,(p.placed i l).2,Int.emod_eq_of_lt (by omega) (by omega)]

end
end Gacs.Paper.Seventeen
