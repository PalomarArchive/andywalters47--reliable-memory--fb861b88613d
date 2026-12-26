module

public import Gacs.Paper.Gap15.ClockRefugeBridge

/-! G · §16.4 → §20.2. After an island, restoring ordinary members for two dwells suffices away from the late band. The clock and the identity of the reference pitch on the restarted side come from the protected cone. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}


namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)


variable {c : Time}

def reserveAt (b : Time) (m : ℕ) :=
    (stateRow j.r j.h e.y b m).age.val + 4002*j.s.Q < j.s.U

theorem warm_again {o : Time} (band : j.protectedBand e.y e.a o e.v)
    (f : Gap15.funded j.s) (room : 400000000 ≤ j.s.plan.R)
    (lo : o+j.s.high ≤ a) (warm : a+2*j.s.high ≤ b)
    (left : e.interval a b m) (young : e.reserveAt b m)
    (bc : b ≤ c) (span : c ≤ b+61000000*j.s.high)
    (time : c+2*j.s.high ≤ e.v) (row : j.warmRow e.y c e.v) :
    ∃ i, Core j.s i ∧ e.twoWarm c e.v i := by
  obtain ⟨i,core,clean⟩ := e.refuge band room
  have first := e.body f left
  have old := first.rows b ⟨le_self_add.trans warm,le_rfl⟩
  have mi := Nat.lt_of_succ_lt first.inside.2
  have ii := Nat.lt_of_succ_lt core.inner.2
  have gap := pitch_distance (s:=j.s) (n:=j.s.Q) old.2.1 mi i ii
    (by omega) (by omega)
  refine ⟨i,core,core.inner.1,core.inner.2,time,row,?_⟩
  intro w h
  have end' : w ≤ e.v := h.2.trans ((add_le_add le_rfl
    (by rw [two_mul];exact le_self_add)).trans time)
  have long : w ≤ b+62000000*j.s.high := by
    apply h.2.trans
    apply le_trans _ (margin_price j.s span)
    exact add_le_add le_rfl (le_mul_of_one_le_left' (by norm_num))
  have gain := first.forward_drift core warm long (bc.trans h.1) (clean.sub le_rfl lo end')
  have sz := core.size
  unfold reserveAt at young
  unfold openAge
  omega

def restored (b u : Time) :=
  ∃ c, u+j.s.high ≤ c ∧ c ≤ b+61000000*j.s.high ∧ c+2*j.s.high ≤ e.v ∧
    j.warmRow e.y c e.v

theorem after_damage (f : Gap15.funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (unpaid : e.unresolved)
    (lo : e.u+j.s.high ≤ a) (hi : a ≤ e.u+(bridgeLimit j.s:Time)*j.s.high)
    (warm : a+2*j.s.high ≤ b) (left : e.interval a b m) (young : e.reserveAt b m)
    (jump : b ≤ u) (dry : j.clearBand e.y u e.v) (restart : e.restored b u) :
    ∃ c i, u+j.s.high ≤ c ∧ c ≤ b+61000000*j.s.high ∧
      Core j.s i ∧ e.twoWarm c e.v i ∧ e.lateObstruction c e.v i := by
  obtain ⟨c,clear,span,time,row⟩ := restart
  obtain ⟨i,core,d⟩ := e.warm_again e.band f (room_of_width j.s room) lo warm left young
    (jump.trans (le_self_add.trans clear)) span time row
  exact ⟨c,i,clear,span,core,d,e.bridge_obstruction f room unpaid lo hi warm left
    jump dry clear span d⟩


end Stage.Pending

end
end Gacs.Paper.Frontier
