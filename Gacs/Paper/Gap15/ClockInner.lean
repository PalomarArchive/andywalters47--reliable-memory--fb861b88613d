module

public import Gacs.Paper.Gap15.ClockCone

/-! G · §16.4 → §20.2. After one complete pin clearance, every delayed observation in the cone has all of the actual lower tests and the ordinary member rule. We require one interior reference pitch below the last Q ages. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage.Solid
variable {p : Design} {δ : ℝ} {j : Stage p δ} {o : ℤ} {w : Time} {i : ℕ}


theorem view (h : j.Solid o a b) (deep : ¬j.fresh (j.pinTime a Twelve.reach) v)
    (hi : v ≤ b) (now : clipped j o x v) : Gap15.viewed j.A x v := by
  obtain ⟨k,on,rfl⟩ := now.site
  have kq : k < j.s.Q := by unfold recessed at on;omega
  intro t tv near
  have late : j.pinTime a Twelve.reach+j.s.high < t := by
    change v < t+j.s.high at near
    have early : j.pinTime a Twelve.reach+2*j.s.high < v := lt_of_not_ge deep
    rw [two_mul,← add_assoc] at early
    exact lt_of_add_lt_add_right (early.trans near)
  have ok := h.guard _ kq t ⟨le_self_add.trans (le_self_add.trans late.le),tv.trans hi⟩
  exact ⟨⟨fun _ d => False.elim ((le_add_self.trans_lt late).not_ge d),
    fun _ => ok⟩,ok⟩

theorem ordinary (h : j.Solid o a b) (inner : 0 < i ∧ i+1 < j.s.Q)
    (low : ∀ u ∈ Set.Ico a b, j.belowAt o i u)
    (start : j.pinTime a Twelve.reach ≤ w) (fin : v ≤ b)
    (now : clipped j o x v) (next : Seven.nextSwitch j.h x w v) :
    j.openWait x w v := by
  obtain ⟨k,on,rfl⟩ := now.site
  have kq : k < j.s.Q := by unfold recessed at on;omega
  let z := headAt j.r j.h ⟨Nineteen.place j.s o k,w⟩
  have dt : w ∈ Set.Ico a b := ⟨le_self_add.trans start,next.1.trans_le fin⟩
  have row := h.row w ⟨dt.1,dt.2.le⟩
  have early : z.age.val < j.s.U-1 :=
    lt_trans (Nat.lt_succ_self _) (whole_early row inner kq (low _ dt))
  refine ⟨?_,h.quiet on start dt.2.le,.inr ?_,early,.inr (row.2.2 k kq).2⟩
  · have m : z.kind = .member := (row.2.2 k kq).2
    change z.kind.live;rw [m];trivial
  intro u wu uv
  have dom : u ∈ Set.Icc a b := ⟨dt.1.trans wu,uv.le.trans fin⟩
  exact ports_no_split (j.whole_read kq (h.row u dom) (h.guard _ kq u dom))

end Stage.Solid

end
end Gacs.Paper.Frontier
