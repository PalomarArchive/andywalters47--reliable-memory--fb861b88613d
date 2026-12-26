module

public import Gacs.Paper.S17.Depot

/-! Lemma 17.2(4) produces the full member domain needed by
§20. Carry the two actual shoulders and only the unaffected exterior
links, at every possible date of return. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Rob)
variable {s : Level} {S D : Type} {M : Rob S D} {h : History ℤ S}
    {v w : Beam s} {a N H t : ℕ} {c : ℕ → Cell s}

structure Divide (x y : Beam s) (c : ℕ → Cell s) (t : ℕ) where
  atSeam : ℕ
  inside : atSeam+1 < s.Q
  left : x.d ≤ atSeam
  right : atSeam+1+y.d < s.Q
  points : x.toward = true
  opposite : y.toward = false
  lower : ∀ i, i ≤ x.d → c (atSeam-i) = (x.cell t i).toCell
  upper : ∀ i, i ≤ y.d → c (atSeam+1+i) = (y.cell t i).toCell
  members : ∀ i, i < s.Q → (c i).kind = .member ∧ (c i).addr.val = i
  unaffected : ∀ i, i+1 < s.Q → i < atSeam-x.d ∨ atSeam+1+y.d ≤ i →
    siblings (c i) (c (i+1)) true

/-- The joint and the old outside links suffice for a full
addressed domain. No agreement at a later date is assumed. -/
theorem splice (q : Divide v w c t) (z : sewn v w t) : Thirteen.full c := by
  have e := q.members
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i g
    simp [(e i g).1,Kind.live]
  · intro i b
    by_cases g : i < q.atSeam-v.d ∨ q.atSeam+1+w.d ≤ i
    · exact q.unaffected i b g
    have m := q.left
    rcases lt_trichotomy i q.atSeam with r|r|r
    · let j := q.atSeam - (i+1)
      have l : j < v.d := by unfold j; omega
      have d := swap _ _ _ (z.2.1 j l)
      rw [Bool.not_not,q.points] at d
      have a := q.lower j l.le
      have f := q.lower (j+1) l
      rw [show q.atSeam-j = i+1 by unfold j; omega] at a
      rw [show q.atSeam-(j+1) = i by unfold j; omega] at f
      rw [a,f]
      exact d
    · subst i
      have l := q.lower 0 (Nat.zero_le _)
      have y := q.upper 0 (Nat.zero_le _)
      rw [Nat.sub_zero] at l
      rw [Nat.add_zero] at y
      rw [l,y,← q.points]
      exact z.1
    let j := i-(q.atSeam+1)
    have l : j < w.d := by unfold j; omega
    have d := z.2.2 j l
    rw [q.opposite,Bool.not_false] at d
    have a := q.upper j l.le
    have f := q.upper (j+1) l
    rw [show q.atSeam+1+j = i by unfold j; omega] at a
    rw [show q.atSeam+1+(j+1) = i+1 by unfold j; omega] at f
    rw [a,f]
    exact d
  intro i g
  rw [index,(e i g).2,Int.emod_eq_of_lt (by omega) (by omega)]

def laid (v w : Beam s) (c : ℕ → Cell s) (t : ℕ) :=
  Nonempty (Divide v w c t) ∨ Nonempty (Divide w v c t)

structure Worksite (v w : Beam s) (M : Rob S D) (h : History ℤ S)
    (a H N : ℕ) : Prop where
  period : M.P.upper = H
  faces : w.toward = !v.toward
  opposed : w.rise = !v.rise
  phase : -(s.U:ℤ)+2 ≤ line v 0 0 + line w 0 0
  fault : line v 0 0 + line w 0 0 ≤ -3
  meet : ∀ t, t ≤ N → contact v w t
  reads : ∀ t, t < N → pending v w t →
    Nonempty (AtTick v w M h a t) ∧ Nonempty (AtTick w v M h a t)
  enough : 2*v.d*(4*H) ≤ N ∧ 2*w.d*(4*H) ≤ N

/-- The dwell and observed field hypotheses give the service log
required for the physical rejoining proof, on each arm. -/
theorem log_of_worksite (p : Worksite v w M h a H N) : Logs v w (4*H) N := by
  refine ⟨p.faces,p.opposed,p.phase,p.fault,p.meet,?_,?_⟩
  · intro t l b
    obtain ⟨⟨m⟩,⟨n⟩⟩ := p.reads _ l b
    exact ⟨records m,records n⟩
  intro b
  cases N with
  | zero =>
    have z := M.P.pos.trans_le M.P.ordered
    rw [p.period] at z
    have m : 0 < H := by exact_mod_cast z
    exact ⟨fun t l => by omega,fun t l => by omega⟩
  | succ n =>
    obtain ⟨⟨e⟩,⟨f⟩⟩ := p.reads n (Nat.lt_succ_self _) (fun i l => b i (by omega))
    exact ⟨cadence e.reader p.period,cadence f.reader p.period⟩

/-- By the service deadline the two surviving sides form one
full member colony, in either orientation of the discontinuity.
The purge, revival and pre-mark conditions remain separate. -/
theorem restored (p : Worksite v w M h a H N) (r : Anchorage v w)
    (row : ℕ → ℕ → Cell s) (g : ∀ t, t ≤ N → laid v w (row t) t) :
    ∃ t, t ≤ N ∧ Thirteen.full (row t) ∧ ∀ i, i < s.Q → (row t i).kind = .member := by
  obtain ⟨t,l,u⟩ := suture (log_of_worksite p) r p.enough.1 p.enough.2
  have r₀ := g t l
  unfold laid at r₀
  rcases r₀ with y₀|y₀
  · obtain ⟨y⟩ := y₀
    exact ⟨t,l,splice y u,fun i k => (y.members i k).1⟩
  obtain ⟨y⟩ := y₀
  have q : joinedAt w v t := by
    unfold joinedAt
    rw [p.faces]
    exact swap _ _ _ u.1
  exact ⟨t,l,splice y ⟨q,u.2.2,u.2.1⟩,fun i k => (y.members i k).1⟩

end
end Gacs.Paper.Seventeen
