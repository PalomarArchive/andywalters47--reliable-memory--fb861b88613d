module

public import Gacs.Paper.Gap15.ClockPriorPhase

/-! G · §16.4 → §20.2. The only blockers needed on the old side of a split are continuing members or live extensions before their terminal call. Link accounting includes the past read margin. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}


theorem prior_link (now : j.priorCell o a ⟨x,v⟩)
    (lag : u+j.s.low/4 ≤ v) (near : v ≤ u+j.s.high)
    (edge : DelayLink j.r j.h ⟨y,u⟩ ⟨x,v⟩ 0 0)
    (other : resident j.r j.h o ⟨y,u⟩)
    (kind : calm (headAt j.r j.h ⟨y,u⟩))
    (short : j.calls x v ≤ Seventeen.pause)
    (read : j.priorCell o a ⟨y,u⟩ → splitBalance j.r j.h b ⟨y,u⟩ 0) :
    splitBalance j.r j.h b ⟨x,v⟩ (j.calls x v) := by
  have price := read ⟨other,kind,now.2.2.move lag (by
    rcases edge.2 with ⟨e,_⟩|⟨e,_⟩ <;> omega)⟩
  exact price.blocked near edge (j.inside_radius now.1) short

theorem prior_birth (now : j.priorCell o a ⟨x,v⟩)
    (lag : u+j.s.low/4 ≤ v) (near : v ≤ u+j.s.high)
    (act : Control.Follows (j.inputAt x u) (j.data x v))
    (sleep : (j.data x u).kind = .latent)
    (out : (headAt j.r j.h ⟨x,v⟩).kind ≠ .member)
    (read : ∀ y, j.priorCell o a ⟨y,u⟩ → splitBalance j.r j.h b ⟨y,u⟩ 0) :
    splitBalance j.r j.h b ⟨x,v⟩ (j.calls x v) := by
  have early := now.2.1.resolve_right out
  obtain ⟨_,y,r,loc,same,rad,_⟩ := j.arm_issuer act sleep now.1 out (early_of_calm early)
  have short : j.calls x v ≤ Seventeen.pause :=
    (first_phase act sleep now.1.1 now.1.2.1 out).1.le
  exact j.prior_link now lag near ⟨loc,.inl ⟨by unfold age; rw [same],rad⟩⟩ r
    (.inl (same.symm ▸ early)) short (read y)

end Stage

end
end Gacs.Paper.Frontier
