module

public import Gacs.Paper.S17.Decision

/-! Lemma 17.2(4) for §20. Calls are required only up to actual
sibling contact. The proof derives preservation of both slopes and
that the low side stays low, until its discrepancy is eliminated. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {v w : Beam s} {t u N T : ℕ}

def joinedAt (v w : Beam s) (t : ℕ) :=
  siblings (v.cell t 0).toCell (w.cell t 0).toCell v.toward

def pending (v w : Beam s) (t : ℕ) := ∀ i, i ≤ t → ¬joinedAt v w i

def offered (v : Beam s) (T N : ℕ) :=
  ∀ t, t+T ≤ N → ∀ i, i < v.d → ∃ u, t ≤ u ∧ u < t+T ∧ v.service u i = true

structure Pairing (v w : Beam s) (T N : ℕ) : Prop where
  faces : w.toward = !v.toward
  opposed : w.rise = !v.rise
  first : -(s.U:ℤ)+2 ≤ line v 0 0 + line w 0 0
  gap : line v 0 0 + line w 0 0 ≤ -3
  meet : ∀ t, t ≤ N → contact v w t
  call : ∀ t, t < N → pending v w t → Call v w t ∧ Call w v t
  fair : pending v w N → offered v T N ∧ offered w T N

/-- Across matched sites a genuine sibling gap has absolute signed
jump one, so the local detection test cannot give a false fracture. -/
theorem open_seam (q : contact v w t) (h : fracture v w t) :
    ¬joinedAt v w t := by
  intro k
  have g := (link_facts _ _ _ k).1
  have p := neighbours q
  unfold fracture jump signed at h
  rcases g with g|⟨u,z,y⟩|⟨u,z,y⟩
  · rw [(Fifteen.common_offset g).1] at h
    simp only [common,layer,ahead] at g
    split at h <;> omega
  · rw [(Fifteen.cut_offset y z).2] at h
    unfold ahead at u
    split at h <;> omega
  rw [(Fifteen.cut_offset y z).1] at h
  unfold ahead at u
  split at h <;> omega

/-- The signed sum is odd because contact is between consecutive
addresses. Only its size and orientation need be supplied. -/
theorem odd_seam (h : Pairing v w T N) : apart (bank v) (bank w) 0 := by
  refine ⟨h.gap,?_⟩
  have d := neighbours (h.meet 0 (Nat.zero_le _))
  change ∃ z : ℤ, line v 0 0 + line w 0 0 = 2*z+1
  unfold line potential signed height
  rw [h.opposed]
  cases e : v.rise <;> simp only [Bool.not_true,Bool.not_false,ite_true,
    Bool.false_eq_true,ite_false]
  · rcases d with m|m
    · exact ⟨timeAt w 0 0 - timeAt v 0 0 - 1,by omega⟩
    exact ⟨timeAt w 0 0 - timeAt v 0 0,by omega⟩
  rcases d with m|m
  · exact ⟨timeAt v 0 0 - timeAt w 0 0,by omega⟩
  exact ⟨timeAt v 0 0 - timeAt w 0 0 - 1,by omega⟩

structure Holding (v w : Beam s) (t : ℕ) : Prop where
  left : slope (line v t) v.d
  right : slope (line w t) w.d
  short : -(s.U:ℤ)+2 ≤ line v t 0 + line w t 0
  low : fracture v w t
  high : fracture w v t
  apart : pending v w t

/-- The initial sign and size tests remain valid and the shoulder
links stay in place through all pre-contact calls. -/
theorem invariant (h : Pairing v w T N) (p : t ≤ N)
    (z : awake (bank v) (bank w) t) : Holding v w t := by
  have one : ∀ u, u ≤ t → slope (line v u) v.d → slope (line w u) w.d →
      -(s.U:ℤ)+2 ≤ line v u 0 + line w u 0 → (∀ k, k < u → ¬joinedAt v w k) →
      Holding v w u := by
    intro u l a b m g
    have e : line v u 0 + line w u 0 ≤ -3 := (z u l).1
    have c := h.meet u (l.trans p)
    have r : fracture v w u := by
      unfold fracture
      rw [seam_jump c h.opposed m e]
      omega
    have q : ¬joinedAt v w u := open_seam c r
    have cc : contact w v u := by
      unfold contact
      rw [h.faces]
      exact reversed c
    refine ⟨a,b,m,r,?_,?_⟩
    · unfold fracture
      have k : v.rise = !w.rise := by rw [h.opposed,Bool.not_not]
      rw [seam_jump cc k (by omega) (by omega)]
      omega
    intro i x
    rcases eq_or_lt_of_le x with rfl|f
    · exact q
    exact g i f
  suffices ∀ u, u ≤ t → Holding v w u from this t le_rfl
  intro u
  induction u with
  | zero =>
    intro m
    exact one 0 m (initial_slope v) (initial_slope w) h.first (fun i k => by omega)
  | succ u ih =>
    intro l
    have r := ih (by omega)
    have c := h.call u (by omega) r.apart
    have f := fun {i} (k : i ≤ v.d) => step c.1 r.low r.left k
    have g := fun {i} (k : i ≤ w.d) => step c.2 r.high r.right k
    apply one (u+1) l
    · intro i k
      rw [f k,f k.le]
      exact holds r.left i k
    · intro i k
      rw [g k,g k.le]
      exact holds r.right i k
    · rw [f (Nat.zero_le _),g (Nat.zero_le _)]
      exact r.short.trans (add_le_add (bound _ _ _ _).1 (bound _ _ _ _).1)
    exact fun i k => r.apart i (by omega)

end
end Gacs.Paper.Seventeen
