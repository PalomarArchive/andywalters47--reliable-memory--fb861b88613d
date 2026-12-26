module

public import Gacs.Paper.Gap15.ClockReach
public import Gacs.Paper.Gap15.ClockSlots
public import Gacs.Paper.Frontier.Queries

/-! G · §16.4 → §20.2. The current decoder supplies a real last candidate and any of its members as the endpoint. This buys the residual lookback, precise address and terminal distance without an assumed last observation. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)

theorem member_at (lo : e.u ≤ v) (hi : v ≤ e.v) :
    ∃ t, Nineteen.last j.r j.h e.y t v ∧
    ∀ i < j.s.Q, resident j.r j.h e.y ⟨Nineteen.place j.s e.y i,t⟩ ∧
      (headAt j.r j.h ⟨Nineteen.place j.s e.y i,t⟩).addr.val = (i:ℤ) := by
  have on := e.watched.2.2.2.2
  rw [← e.holds _ lo hi] at on
  obtain ⟨t,g,_⟩ := Nineteen.actual j.r j.h j.gridline on
  refine ⟨t,g,?_⟩
  intro i l
  let x := Nineteen.place j.s e.y i
  let z := headAt j.r j.h ⟨x,t⟩
  have m := g.2.2.1.2.2
  have k : z.kind = .member := (m.2 _ l).2
  have law : Twelve.legal z.toHead := j.legal_read x t
  have fit : innerAddr j.s z.addr := by
    change Twelve.legal z.toHead at law
    simp only [Twelve.legal,k] at law
    exact law
  have eq : z.addr.val = (i:ℤ) :=
    (Int.emod_eq_of_lt fit.1 fit.2).symm.trans (m.1.2 i l)
  refine ⟨⟨?_,?_,?_⟩,eq⟩
  · change z.kind.live;rw [k];trivial
  · change z.kind ≠ .germ;rw [k];decide
  change x = e.y + z.addr.val * j.s.B
  rw [eq];rfl

theorem latest_member : ∃ t, Nineteen.last j.r j.h e.y t e.v ∧
    ∀ i < j.s.Q, resident j.r j.h e.y ⟨Nineteen.place j.s e.y i,t⟩ ∧
      (headAt j.r j.h ⟨Nineteen.place j.s e.y i,t⟩).addr.val = (i:ℤ) :=
  e.member_at e.order le_rfl

/-- Every cell of the row at such a date is a member. -/
theorem last_calm {t : Time} {i : ℕ} (lastAt : Nineteen.last j.r j.h e.y t v) (l : i < j.s.Q) :
    calm (headAt j.r j.h ⟨Nineteen.place j.s e.y i,t⟩) :=
  .inr (lastAt.2.2.1.2.2.2 _ l).2

theorem of_timed {t : Time} {i : ℕ}
    (lastAt : Nineteen.last j.r j.h e.y t e.v) (l : i < j.s.Q)
    (addr : (headAt j.r j.h ⟨Nineteen.place j.s e.y i,t⟩).addr.val = (i:ℤ))
    (paid : Timed j.r j.h e.u ⟨Nineteen.place j.s e.y i,t⟩ k d)
    (wind : k = 0 ∨ k = 1 ∧
      (headAt j.r j.h ⟨Nineteen.place j.s e.y i,t⟩).age.val ≤ 2*j.s.Q)
    (room : 2*d ≤ j.s.plan.R*j.s.Q) : Nonempty (Slow j.r j.h e.u e.v) := by
  obtain ⟨c,l₀,r⟩ := paid
  refine ⟨⟨_,_,_,?_,r,?_,?_,(Nat.mul_le_mul_left 2 l₀).trans room⟩⟩
  · have eq : (Nineteen.lookback j.s:Time) = (2*j.s.Q:Time)*j.s.high := by
      unfold Nineteen.lookback Level.high;push_cast;rfl
    exact lastAt.2.1.le.trans_eq (congrArg (t+·) eq)
  · unfold age
    rcases wind with g|⟨g,h⟩
    · rw [g,zero_mul]
      have := (headAt j.r j.h ⟨Nineteen.place j.s e.y i,t⟩).age.isLt
      omega
    rw [g,one_mul,add_comm]; exact Nat.add_le_add_left h _
  change ((headAt j.r j.h ⟨Nineteen.place j.s e.y i,t⟩).addr.val - center j.s).natAbs ≤ 2*j.s.Q
  rw [addr]
  unfold center
  omega

theorem baseline (s : Level) : 2*initialFee ≤ s.plan.R*s.Q := by
  have a : 2*initialFee ≤ s.plan.R := le_trans (by decide : 2*initialFee ≤ 9^3*(9+1))
    ((Nat.mul_le_mul (Nat.pow_le_pow_left s.plan.wide _) (Nat.add_le_add_right s.plan.wide _)).trans
    s.plan.ample)
  exact a.trans (Nat.le_mul_of_pos_right _ (by have := (stages s).1;omega))

theorem steady (clean : j.clearBand e.y e.u e.v) (on : j.uninterrupted e.y e.u e.v) :
    Nonempty (Slow j.r j.h e.u e.v) := by
  obtain ⟨t,lastAt,g⟩ := e.latest_member
  have l : 0 < j.s.Q := by have := (stages j.s).1;omega
  obtain ⟨res,eq⟩ := g 0 l
  exact e.of_timed lastAt l eq
    (j.ordinary_read (j.clear_view clean) on le_rfl 0 lastAt.1 res (e.last_calm lastAt l)) (.inl rfl) (baseline _)

end Stage.Pending

end
end Gacs.Paper.Frontier
