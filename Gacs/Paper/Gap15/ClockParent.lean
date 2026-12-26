module

public import Gacs.Paper.Gap15.ClockReset

/-! G · §16.4 → §20.2. Trace a nongerm activation to the actual adjacent old input. Even during repair only a wrap can escape the one-step loss bound. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ}

def crosses (x : ℤ) (u v : Time) :=
  (headAt j.r j.h ⟨x,u⟩).kind.live ∧
  wraps (headAt j.r j.h ⟨x,u⟩).age (headAt j.r j.h ⟨x,v⟩).age

/-- What must be known about an earlier cell for a jump from it to be priced. -/
def tame (x : ℤ) (u v : Time) :=
  ((headAt j.r j.h ⟨x,u⟩).kind.live → calm (headAt j.r j.h ⟨x,u⟩)) ∧
  (¬(headAt j.r j.h ⟨x,u⟩).kind.live → (headAt j.r j.h ⟨x,v⟩).kind ≠ .member)

theorem jumped (k : ℕ)
    (act : Control.Follows (j.inputAt x u) (j.data x v))
    (present : (j.data x u).kind ≠ .vac)
    (now : resident j.r j.h o ⟨x,v⟩) (soft : calm (headAt j.r j.h ⟨x,v⟩)) (past : j.tame x u v) :
    j.crosses x u v ∨ ∃ y, resident j.r j.h o ⟨y,u⟩ ∧ calm (headAt j.r j.h ⟨y,u⟩) ∧
      age j.r j.h ⟨y,u⟩ k ≤ age j.r j.h ⟨x,v⟩ k + 1 ∧
      radius j.r j.h ⟨y,u⟩ ≤ radius j.r j.h ⟨x,v⟩ + 1 := by
  by_cases silent : (j.data x u).kind = .latent
  · obtain ⟨b,c,i,_,_,anim,addr,ok,eq⟩ := act.nongerm silent now.1 now.2.1
    have adj : (j.inputAt x u).adjacent b = true := ((animate_iff _ _).mp anim).2.2
    let y := Ten.shift x b j.M.B
    have seen : ((j.inputAt x u).side b).2 = j.data y u := (nearby adj).2
    have read : ((Control.front (j.inputAt x u)).side b).toCell =
        headAt j.r j.h ⟨y,u⟩ := congrArg (fun z => z.repair.toCell) seen
    change ((Control.front (j.inputAt x u)).side b).toCell.addr.val = _ at addr
    change headAt j.r j.h ⟨x,v⟩ = _ at eq
    rw [read] at addr eq ok
    have loc : y = x+sign b*j.s.B := by
      change Ten.shift x b j.s.B = _
      cases b <;> simp [Ten.shift,sign,sub_eq_add_neg]
    have line : (headAt j.r j.h ⟨y,u⟩).addr.val = (headAt j.r j.h ⟨x,v⟩).addr.val + sign b := by
      rw [eq]; exact addr
    have cold : ¬(headAt j.r j.h ⟨x,u⟩).kind.live := fun l => l.2 silent
    have ageOf : (headAt j.r j.h ⟨y,u⟩).age = (headAt j.r j.h ⟨x,v⟩).age := by rw [eq]; rfl
    refine .inr ⟨y,⟨ok.2.1,fun e => now.2.1 ?_,?_⟩,
      .inl (ageOf.symm ▸ soft.resolve_right (past.2 cold)),?_,?_⟩
    · rw [eq]; exact ok.2.2.1.mpr e
    · change y = _
      rw [line,add_mul,← add_assoc,← now.2.2]
      exact loc
    · unfold age
      rw [eq]
      exact Nat.le_succ _
    · unfold radius
      rw [line]
      cases b <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] <;> omega
  have was : (j.data x u).kind.live := ⟨present,silent⟩
  rcases loss_or_reset act was now.1 with wrap|⟨kind,addr,loss⟩
  · exact .inl ⟨was,wrap⟩
  change (headAt j.r j.h ⟨x,u⟩).addr = (headAt j.r j.h ⟨x,v⟩).addr at addr
  change (headAt j.r j.h ⟨x,u⟩).age.val ≤ (headAt j.r j.h ⟨x,v⟩).age.val+1 at loss
  refine .inr ⟨x,⟨was,fun e => now.2.1 (kind.symm.trans e),?_⟩,past.1 was,?_,?_⟩
  · rw [addr];exact now.2.2
  · unfold age;omega
  unfold radius;rw [addr];omega

end Stage

end
end Gacs.Paper.Frontier
