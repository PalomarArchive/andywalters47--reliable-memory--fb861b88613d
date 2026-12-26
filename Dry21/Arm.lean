module

public import Gacs.Paper.Gap15.ClockInwardStep
public import Gacs.Paper.Gap15.ClockPriorPhase

/-! §16.4. Follow the last activation of a surviving extension. Charge one
unit for the final partial dwell and one for the inward sibling. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1100000

variable {s : Level} {a b t u v w : Time} {o x y : ℤ} {n k m l : ℕ}

theorem priorPhase.weaken (h : priorPhase s a v k) (lag : u ≤ v)
    (more : k ≤ n) : priorPhase s a u n :=
  (add_le_add_left lag _).trans (h.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr more) zero_le) _))

theorem arm_rise {d : Control.D s} {i : Ten.Input (Control.S s)}
    (call : Control.Follows i d) (old : i.center.2.kind.live)
    (live : d.kind.live) (out : d.kind ≠ .member) :
    d.repair.age.val ≤ (Control.cells i).center.age.val + 1 := by
  obtain ⟨_,_,_,age⟩ := arm_motion call old live out
  rw [← age,Control.movement,Control.marchStep]
  dsimp only
  split
  · rename_i h
    rw [(plus_age h.2.2.1).1]
  exact Nat.le_succ _

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)

def oldArm (o x : ℤ) (a t : Time) (n k : ℕ) :=
  j.thin o x t n ∧ priorPhase j.s a t ((headAt j.r j.h ⟨x,t⟩).age.val+k)

def innerWitness (o : ℤ) (a u b : Time) (n k m : ℕ) :=
  ∃ t ∈ Set.Icc u b, ∃ y, resident j.r j.h o ⟨y,t⟩ ∧
    radius j.r j.h ⟨y,t⟩ + 1 = m ∧ (headAt j.r j.h ⟨y,t⟩).age.val ≤ n+1 ∧
    priorPhase j.s a t ((headAt j.r j.h ⟨y,t⟩).age.val+(k+2))

theorem oldArm_held (now : j.oldArm o x a v n k) (earlier : t ≤ v)
    (eq : j.h x t = j.h x v) (more : k ≤ l) : j.oldArm o x a t n l := by
  have same := (j.data_eq eq 0).1
  refine ⟨?_,now.2.weaken earlier ?_⟩
  · simpa only [thin,resident,same] using now.1
  rw [same]
  omega

/-- If no activation supplies an issuer on this suffix, every earlier
held value in the suffix is from the final life, with its own price. -/
theorem last_life (f : Gap15.funded j.s) (dry : j.clearBand o a b)
    (cap : n ≤ Gap15.stopAt j.s) (low : a+2*j.s.high ≤ u)
    (lo : u+j.s.high ≤ t) (hi : v ≤ b) (tv : t < v)
    (sw : switch j.h x v) (now : j.oldArm o x a v n k)
    (rad : radius j.r j.h ⟨x,v⟩ = m) (no : ¬j.innerWitness o a u b n k m) :
    j.oldArm o x a t n (k+1) := by
  obtain ⟨d,rfl⟩ := switches_integer j.gridline sw
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    obtain ⟨w,stamp,next,_⟩ := Thirteen.prior j.ground.regular.finite (zero_le.trans_lt tv) sw
    have deep : ¬j.fresh a d := ((low.trans (le_self_add.trans lo)).trans_lt tv).not_ge
    have on := (j.late_prior dry deep hi now.1.1 next).1
    have guard := (j.clear_view dry _ d deep hi now.1.1 d le_rfl
      (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))).2
    obtain ⟨z,wz,wait,near,eq,hit⟩ := observation j.ground.tests j.ground.regular.right
      j.ground.regular.finite stamp next on guard
    change j.h x z = j.h x w at eq
    have act := j.physical _ _ _ hit
    rcases (j.arm_back dry deep hi now.1.1 now.1.2.1 stamp next).2 with old|off
    · have rise : (headAt j.r j.h ⟨x,d⟩).age.val ≤ (headAt j.r j.h ⟨x,w⟩).age.val+1 := by
        rw [← (j.data_eq eq 0).1]
        have live := old.1.1
        rw [← (j.data_eq eq 0).1] at live
        exact arm_rise act live now.1.1.1 now.1.2.1
      have was : j.thin o x w n := ⟨old.1,old.2.1,old.2.2.trans now.1.2.2⟩
      rcases le_or_gt w t with wt|tw
      · have same := (j.data_eq (throughout j.ground.regular.right next wt tv) 0).1
        refine ⟨?_,now.2.weaken tv.le ?_⟩
        · simpa only [thin,resident,same] using was
        rw [same]
        omega
      have wasRad : radius j.r j.h ⟨x,w⟩ = m := by
        unfold radius at rad ⊢
        rwa [j.same_address old.1 now.1.1]
      have before : j.oldArm o x a w n k :=
        ⟨was,now.2.move ((add_le_add_left wz.le _).trans wait) (by omega)⟩
      obtain ⟨l,rfl⟩ := switches_integer j.gridline stamp
      exact ih l (by exact_mod_cast next.1) (next.1.le.trans hi) tw stamp before wasRad
    have silent : (j.data x z).kind = .latent := by
      change (j.cell (j.h x z)).2.kind = _
      rw [eq]
      exact by_contradiction fun h => off.1 ⟨(p.present j.n _).mp on,h⟩
    have young : (headAt j.r j.h ⟨x,d⟩).age.val < j.s.U-1 :=
      (now.1.2.2.trans cap).trans_lt ((le_self_add.trans le_self_add).trans_lt f.cover)
    obtain ⟨_,y,res,_,same,closer,_⟩ := j.arm_issuer act silent now.1.1 now.1.2.1 young
    apply False.elim
    apply no
    refine ⟨z,⟨le_of_add_le_add_right (lo.trans (tv.trans near).le),
      le_self_add.trans (wait.trans hi)⟩,y,res,closer.trans rad,?_,?_⟩
    · rw [same]
      exact now.1.2.2.trans (Nat.le_succ _)
    rw [same]
    exact now.2.weaken (le_self_add.trans wait) (by omega)

end Stage
end
end Gacs.Paper.Frontier

