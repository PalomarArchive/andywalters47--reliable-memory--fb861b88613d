module

public import Loss21.Pin
public import Dry21.Pair
public import Gacs.Paper.Frontier.RainGlassIncoming
public import Gacs.Paper.S20.Before

/-! §19.5. Every covered observation from the last strict capture up
to the birth has that capture's word. The structural lookback remains strict. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1100000

variable {s : Level} {a b t u v w : Time} {o x y : ℤ} {n k m l : ℕ}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)

theorem read_two_periods {j : Stage p e}
    (stamp₀ : captures j.r j.h o w)
    (dates : linkedDates j.r j.h o w v)
    (final : ∀ z, w < z → z < v → ¬captures j.r j.h o z)
    (recent : v ≤ w+2*j.s.next.high)
    (wt : w ≤ t) (tv : t < v) (clear : ¬marked j.s j.L j.h o t)
    (safe : unobstructed j.r j.h o t) :
    decoded j.r j.h o t = fromRow j.r j.h o w := by
  obtain ⟨z,_,zt,near,stamp⟩ := dates t ⟨wt,tv.le⟩
  obtain ⟨i,rfl⟩ := grid_candidate _ _ _ j.gridline stamp
  have existsLast : (choices j.r j.h o ⌊t⌋₊).Nonempty :=
    ⟨i,(in_choices ..).mpr ⟨zt,near,stamp⟩⟩
  let q : Time := ((choices j.r j.h o ⌊t⌋₊).max' existsLast : ℕ)
  have pick : Nineteen.last j.r j.h o q t :=
    Nineteen.latest _ _ _ j.gridline t existsLast
  have wq : w ≤ q := le_of_not_gt fun h => pick.2.2.2 w h wt stamp₀.1
  have keep : q ≤ w+2*j.s.next.high := by
    exact pick.1.trans (tv.le.trans recent)
  have word : currentWord j.r j.h o w q := by
    refine ⟨⟨stamp₀,wq,keep,fun z d =>
      dates z ⟨d.1,d.2.trans (pick.1.trans tv.le)⟩⟩,?_⟩
    intro z wz other
    exact final z wz ((other.2.1.trans pick.1).trans_lt tv) other.1
  exact (Nineteen.at_last j.r j.h j.gridline pick clear safe).trans
    ((retained_at j.gridline word).trans (Nineteen.raw_at j.r j.h j.gridline stamp₀).symm)

end Stage

namespace Cradle.Glass
variable {g : Goal} {j : MachineStage g} {c : Time}

/-- Read on the actual left interval just before v. This does not
assume the decoder was unobstructed at the earlier capture itself. -/
theorem LastStamp.vacant {e : j.New} (last : LastStamp j e.x c e.v)
    (init : j.startBirth) (link : linkedDates j.r j.h e.x c e.v) :
    RawPrint j e.x c = j.U.L.vacancy.vac := by
  obtain ⟨l,lv,empty⟩ := e.old
  have av : e.a < e.v := le_self_add.trans_lt e.late
  obtain ⟨t,before,tv⟩ := exists_between (max_lt (max_lt lv av) last.strict)
  have lt := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt before
  have at₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt before
  have wt := (le_max_right _ _).trans_lt before
  have safe : protectedReads j.r j.h := fun _ _ =>
    Nineteen.transparent j.r j.h j.gridline j.ground.regular
      (j.guarded_handover (Assembly.receiver.room g) init)
  have pos : 0 < (Nineteen.lookback j.s:Time) := by
    have := (stages j.s).1
    have := (scales_pos j.s.plan.large j.s.n).2.2
    unfold Nineteen.lookback
    positivity
  have cover := Twenty.read_prior j.r j.h safe e.openAt at₀.le
    (tv.le.trans e.soon) t le_rfl (lt_add_of_pos_right _ pos)
  have earlier := Stage.read_two_periods (j:=j) last.stamp link last.final
    last.recent wt.le tv cover.1 cover.2
  exact (Nineteen.raw_at j.r j.h j.gridline last.stamp).symm.trans
    (earlier.symm.trans (empty t lt tv))

/-- If the retained chain breaks, a missing observation
supplies a whole lookback free of candidates in its open interior. -/
theorem LastStamp.gap {e : j.New} (last : LastStamp j e.x c e.v)
    (current : captures j.r j.h e.x e.v) (missing : ¬linkedDates j.r j.h e.x c e.v) :
    ∃ r, c ≤ r ∧ GapDates j e.x r e.v := by
  unfold linkedDates at missing
  push Not at missing
  obtain ⟨t,ht,none⟩ := missing
  have gap : c+Nineteen.lookback j.s ≤ t :=
    le_of_not_gt (fun k => none c le_rfl ht.1 k last.stamp.1)
  have pos : 0 < (Nineteen.lookback j.s:Time) := by
    have := (stages j.s).1
    have := (scales_pos j.s.plan.large j.s.n).2.2
    unfold Nineteen.lookback
    positivity
  have tv : t < e.v := ht.2.lt_of_ne (fun eq =>
    none e.v last.strict.le eq.ge (eq.trans_lt (lt_add_of_pos_right _ pos)) current.1)
  obtain ⟨r,hr⟩ := exists_add_of_le (le_add_self.trans gap)
  rw [add_comm] at hr
  have cr : c ≤ r := le_of_add_le_add_right (gap.trans hr.le)
  refine ⟨r,cr,last.recent.trans (add_le_add_left cr _),hr.ge.trans tv.le,?_⟩
  intro z rz zt
  exact none z (cr.trans rz.le) (zt.le.trans hr.ge) (hr.trans_lt (add_lt_add_left rz _))

end Cradle.Glass
end
end Gacs.Paper.Frontier
