module

public import Gacs.Paper.Gap15.Inspection

/-! G → F. All physical tests for any short slice on a clean offset of a one-island band. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {i k : ℕ}

namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d) {o o' : ℤ} {dir dir' : Bool} {c : Time}

/-- Test a segment ending before c on any of the approach
pitches, or ending after c along the one continuing collar. -/
theorem quiet_slices (f : Gap15.funded j.s) (m : InspectionBand j.r j.h o i dir a c b)
    (past : a+j.s.high < u) (wait : u+170000*j.s.high ≤ c)
    (prior : ¬atIndex j.r j.h o i u)
    {n : ℕ} (small : n ≤ 6) (last : v ≤ b)
    (clear : ∀ k ≤ 120, Quiet j.s j.L j.h
      ((Locus.ray j.s (Nineteen.place j.s o i) dir).place (32*n+k)) a v) :
    Slices j.A o ((Locus.ray j.s (Nineteen.place j.s o i) dir).place (32*n))
      dir (u+170000*j.s.high) v := by
  intro l w first step done short
  have start : a ≤ l := le_self_add.trans
    (past.le.trans (le_self_add.trans first))
  have seen (k) (hk : k ≤ 120) := Quiet.inside (clear k hk) start done
  have ready := m.ready.trans start
  refine ⟨m.edge _ (by omega),step,short,?_,?_,?_⟩
  · intro k hk
    rw [ray_add]
    exact j.quiet_column (seen k hk) ready
  · intro k hk t ht
    rw [ray_add]
    exact j.quiet_see (seen k hk) ready ht.1 ht.2
  intro k hk t ht
  dsimp only
  rw [ray_add]
  have tv := ht.2.trans done
  have age := first.trans (le_self_add.trans ht.1)
  have cost : ((32*n+k:ℕ):ℤ) ≤ 312 := by omega
  have w := mul_le_mul_of_nonneg_right cost (show (0:ℤ) ≤ j.s.B by simp)
  exact j.quiet_old f ((clear k hk).inside le_rfl tv) m.ready
    (tv.trans (last.trans m.span)) (m.first.trans m.span) m.pre m.addr
    ((ray_distance _ _ _ _).le.trans w) past (le_min age wait) prior

/-- Transfer the observed membership from the unaffected offset
inward to an earlier date on the disputed pitch. -/
theorem recover_at (f : Gap15.funded j.s) (m : InspectionBand j.r j.h o i dir a c b)
    (past : a+j.s.high < u) (wait : u+170000*j.s.high ≤ a+30000000000*j.s.high)
    (prior : ¬atIndex j.r j.h o i u) :
    ∃ v, a+30000000000*j.s.high ≤ v ∧ v ≤ c ∧
      Gap15.belonging j.A o (Nineteen.place j.s o i) v ∧
      Slices j.A o (Nineteen.place j.s o i) dir (u+170000*j.s.high) v := by
  obtain ⟨n,n6,clear⟩ := m.path
  have price : sliceBound j.A := j.slice_bound f
  have eq : a+96000000000*j.s.high+4000000000*j.s.high = a+100000000000*j.s.high := by ring
  have delay : a+30000000000*j.s.high+(n:Time)*(11000000000*j.s.high) ≤
      a+96000000000*j.s.high := by
    apply le_trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (show (n:Time) ≤ 6 by exact_mod_cast n6) zero_le) _)
    exact le_of_eq (by ring)
  have early := le_self_add.trans delay
  have middle := (le_self_add.trans (eq.le.trans m.room))
  have enough := (wait.trans early).trans middle
  have path : Slices j.A o ((Locus.ray j.s (Nineteen.place j.s o i) dir).place (32*n)) dir
      (u+170000*j.s.high) b := j.quiet_slices f m past enough prior n6 le_rfl clear
  have stamped := j.quiet_stamp f m.row (m.edge (32*n) (by omega))
    (clear 0 (by decide)) m.ready (le_self_add.trans (m.room.trans m.first))
  obtain ⟨t,l,h,mem⟩ := path.earlier price stamped (wait.trans early)
    (eq.le.trans (m.room.trans m.first))
  have tc := h.trans (eq.le.trans m.room)
  have pre (k : ℕ) (hk : k ≤ 6) : Slices j.A o
      ((Locus.ray j.s (Nineteen.place j.s o i) dir).place (32*k)) dir (u+170000*j.s.high) c :=
    j.quiet_slices f m past enough prior hk m.first (m.inner k hk)
  obtain ⟨w,wl,wt,hit⟩ := step_out price wait
    (fun k hk => Slices.prefix (pre k (by omega)) tc) mem (delay.trans l.le)
  refine ⟨w,wl,wt.trans tc,hit,?_⟩
  intro v t e g u h
  simpa [Locus.ray] using pre 0 (by decide) e g (u.trans (wt.trans tc)) h

end Stage

end
end Gacs.Paper.Frontier
