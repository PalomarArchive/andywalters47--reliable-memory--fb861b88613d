module

public import Gacs.Paper.Gap15.RimAge
public import Gacs.Paper.Frontier.Column

/-! §16.5 → §20.2. The first high centre already pays the lower dwell. No switch after that date, exterior arm availability or second capture enters the charge. -/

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

namespace RimStrip
variable {j : Stage p e} (s₀ : j.RimStrip o a b (j.s.Q/2))
include s₀

theorem elapsed (room : 400000000 ≤ j.s.plan.R) (start : a+2*j.s.high = u) (paid : a+(lead j.s:Time)*j.s.high ≤ b)
    (first : lowRow j.r j.h o u) (endAt : ¬ j.belowAt o (j.s.Q/2) b) :
    u+j.s.next.low ≤ b := by
  let y := Nineteen.place j.s o (j.s.Q/2)
  let t := EarlyStrip.margin j a
  have q : 400000000 ≤ j.s.Q := room.trans (Nat.le_self_pow (by omega) _)
  have on := Nat.lt_of_succ_lt s₀.inside.2
  have warm : a+j.s.high ≤ u :=
    (add_le_add le_rfl (by rw [two_mul];exact le_self_add)).trans start.le
  have low : u ≤ t := start.ge.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 2820) zero_le))
  have late : t ≤ b := le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2820 ≤ lead j.s by unfold lead;omega))
      zero_le)) paid
  have run : MemberRun j.A y u b :=
    ⟨j.ground,low.trans late,fun v h =>
      ((s₀.rows v ⟨(le_self_add.trans warm).trans h.1,h.2⟩).2.2 _ on).2,
      fun v h => s₀.safe _ on _ ⟨(le_self_add.trans warm).trans h.1,h.2⟩⟩
  have young := j.body_drift (n:=2820) (run.during le_rfl low late)
    (by simpa only [t,EarlyStrip.margin,Nat.cast_ofNat] using
      add_le_add_left (le_self_add.trans warm : a ≤ u) (2820*j.s.high))
    (fun _ pos => (s₀.before_cut on (warm.trans pos.1) (pos.2.trans late)).2)
  change 4*(j.A.F (j.h y u)).age.val ≤ 3*j.s.Q at first
  have initial : (j.A.F (j.h y t)).age.val ≤ j.s.Q := by omega
  have old : j.s.U ≤ (j.A.F (j.h y b)).age.val+j.s.Q := le_of_not_gt endAt
  have large : 4*j.s.Q ≤ j.s.U := le_add_self
  have fresh : (j.A.F (j.h y t)).age.val+j.s.Q < j.s.U := by omega
  obtain ⟨v,tv,vb,last,out,_⟩ := firstExit (P:=fun z => (j.A.F z).age.val+j.s.Q < j.s.U)
    (x:=y) j.ground.regular.right j.ground.regular.finite late fresh (not_lt.mpr old)
  have exactDate := le_antisymm vb (le_of_not_gt fun h =>
    out (s₀.low _ ⟨le_self_add.trans tv.le,h⟩))
  subst v
  have high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have cold (z : Time) (pos : z ∈ Set.Ico t b) : (j.A.F (j.h y z)).frozen.val = 0 :=
    j.thawed_rim s₀.dry s₀.safe (fun _ h => (s₀.rows _ h).cohort)
      (lt_of_lt_of_le (add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) high) _) pos.1)
      pos.2.le (j.rim_self on)
      (j.row_resident (s₀.rows _ ⟨le_self_add.trans pos.1,pos.2.le⟩) on)
  obtain ⟨fast⟩ := Stage.duration low le_rfl (run.during low late le_rfl) cold last initial old
  exact Twenty.lower_period _ _ _ _ rfl fast
end RimStrip


end Stage

end
end Gacs.Paper.Frontier

