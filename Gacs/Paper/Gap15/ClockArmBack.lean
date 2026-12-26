module

public import Gacs.Paper.Gap15.ClockArmCall

/-! G · §16.4 → §20.2. Every observed extension is either a positive-age activation or the continuation of a live extension in the same position with nondecreasing age. Neither case crosses Finish. -/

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

def continuing (o x : ℤ) (w v : Time) :=
  resident j.r j.h o ⟨x,w⟩ ∧ (headAt j.r j.h ⟨x,w⟩).kind ≠ .member ∧
    (headAt j.r j.h ⟨x,w⟩).age.val ≤ (headAt j.r j.h ⟨x,v⟩).age.val

theorem arm_back (dry : j.clearBand o a b) (deep : ¬j.fresh a v) (hi : v ≤ b)
    (now : resident j.r j.h o ⟨x,v⟩) (out : (headAt j.r j.h ⟨x,v⟩).kind ≠ .member)
    (stamp : switch j.h x w) (next : Seven.nextSwitch j.h x w v) :
    ¬j.crosses x w v ∧ (j.continuing o x w v ∨
      (¬(headAt j.r j.h ⟨x,w⟩).kind.live ∧ 0 < (headAt j.r j.h ⟨x,v⟩).age.val)) := by
  obtain ⟨_,g⟩ := j.clear_view dry _ v deep hi now v le_rfl
    (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))
  have occ := (j.late_prior dry deep hi now next).1
  obtain ⟨u,_,_,_,eq,hit⟩ := observation j.ground.tests j.ground.regular.right
    j.ground.regular.finite stamp next occ g
  change j.h x u = j.h x w at eq
  have same := (j.data_eq eq 0).1
  have act := j.physical _ _ _ hit
  by_cases silent : (j.data x u).kind = .latent
  · have cold : ¬(headAt j.r j.h ⟨x,w⟩).kind.live := by
      rw [← same]; exact fun h => h.2 silent
    exact ⟨fun c => cold c.1,.inr ⟨cold,arm_formed act silent now.1 now.2.1 out⟩⟩
  have present : (j.data x u).kind ≠ .vac := by
    apply (p.present j.n _).mp
    change j.M.L.present (j.h x u)
    rwa [eq]
  obtain ⟨kind,addr,nondec⟩ := arm_forward act ⟨present,silent⟩ now.1 out
  change (headAt j.r j.h ⟨x,u⟩).kind = (headAt j.r j.h ⟨x,v⟩).kind at kind
  change (headAt j.r j.h ⟨x,u⟩).addr = (headAt j.r j.h ⟨x,v⟩).addr at addr
  change (headAt j.r j.h ⟨x,u⟩).age.val ≤ (headAt j.r j.h ⟨x,v⟩).age.val at nondec
  rw [same] at kind addr nondec
  refine ⟨?_,.inl ⟨?_,fun h => out (kind.symm.trans h),nondec⟩⟩
  · rintro ⟨_,end₀,zero⟩
    rw [end₀,zero] at nondec
    exact (lt_of_le_of_lt (Nat.zero_le _) (stages j.s).2.2.2.2.2).not_ge nondec
  unfold resident
  rw [kind,addr]
  exact now

end Stage

end
end Gacs.Paper.Frontier
