module

public import Gacs.Paper.Gap15.ClockBurnTime
public import Gacs.Paper.Gap15.ClockSheet

/-! G · §16.4 → §20.2. For a single live interval of one physical extension, all its terminal-age positions lie in a single short time window. The interval need not have a first such position. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {m : ArmPlace j.s}

theorem extended_resident (h : j.extended o m v) :
    resident j.r j.h o ⟨armSite j.s o m,v⟩ ∧
    (headAt j.r j.h ⟨armSite j.s o m,v⟩).kind ≠ .member := by
  obtain ⟨addr,kind⟩ := h
  unfold resident
  rw [kind,addr]
  unfold armKind
  split <;> simp [Kind.live,armSite,Stage.s]

def peak (o : ℤ) (m : ArmPlace j.s) (a b u : Time) :=
  a+j.s.high < u ∧ u ≤ b ∧ j.extended o m u ∧
    (j.data (armSite j.s o m) u).repair.age.val = j.s.U-1

theorem peak_time (dry : j.clearBand o a b)
    (start : a+j.s.high < u) (stop : v ≤ b)
    (on : resident j.r j.h o ⟨y,u⟩) (last : (j.data y u).repair.age.val = j.s.U-1)
    (out : (j.data y v).kind ≠ .member)
    (life : ∀ w ∈ Set.Icc u v, (j.data y w).kind.live) :
    v < u+267*j.s.high := by
  have run : Fourteen.IntervalChecks j.M j.h y u v := by
    refine ⟨j.ground.tests,j.ground.regular.right,j.ground.regular.finite,
      fun w l h => (j.ground.letters _ (life w ⟨l,h⟩)).1,?_⟩
    intro w l h
    apply Fourteen.cover
    rintro t low high ⟨z,loc,bad⟩
    have lim : a < t+3*j.s.high := by
      change w < t+4*j.s.high at low
      rw [show t+4*j.s.high = t+3*j.s.high+j.s.high by ring] at low
      exact lt_of_add_lt_add_right (start.trans (l.trans_lt low))
    exact dry z (j.within_arm on loc) _ lim
      (high.trans (add_le_add_left (h.trans stop) _)) bad
  exact j.burn_time run life last out

theorem peak_span (dry : j.clearBand o a b) (keep : j.armRun o a b)
    (first : j.peak o m a b u) (second : j.peak o m a b v) :
    v < u+267*j.s.high := by
  rcases le_or_gt u v with uv|uv
  case inr => exact uv.trans_le le_self_add
  let y := armSite j.s o m
  have life (w : Time) (q : w ∈ Set.Icc u v) : (j.data y w).kind.live :=
    keep m u v (le_self_add.trans first.1.le) second.2.1 first.2.2.1 second.2.2.1 w q.1 q.2
  have on := (j.extended_resident first.2.2.1).1
  exact j.peak_time dry first.1 second.2.1 on first.2.2.2
    (j.extended_resident second.2.2.1).2 life

theorem cover_peaks (dry : j.clearBand o a b) (keep : j.armRun o a b) :
    ∃ dates : Finset Time, dates.card ≤ 4*j.s.Q ∧
      ∀ m t, j.peak o m a b t → ∃ z ∈ dates, z ≤ t ∧ t < z+534*j.s.high := by
  classical
  have pick (m : ArmPlace j.s) : ∃ z, ∀ t, j.peak o m a b t → z ≤ t ∧ t < z+534*j.s.high := by
    by_cases g : ∃ u, j.peak o m a b u
    · obtain ⟨u,h⟩ := g
      refine ⟨u-267*j.s.high,fun t l => ⟨tsub_le_iff_right.mpr (j.peak_span dry keep l h).le,?_⟩⟩
      apply (j.peak_span dry keep h l).trans_le
      rw [show (u-267*j.s.high)+534*j.s.high =
        (u-267*j.s.high)+267*j.s.high+267*j.s.high by ring]
      exact add_le_add_left (le_tsub_add : u ≤ u-267*j.s.high+267*j.s.high) _
    exact ⟨0,fun t l => (g ⟨t,l⟩).elim⟩
  choose date pay using pick
  refine ⟨Finset.univ.image date, Finset.card_image_le.trans ?_,
    fun m t g => ⟨date m,Finset.mem_image_of_mem _ (Finset.mem_univ _),pay m t g⟩⟩
  simp [ArmPlace];omega

end Stage

end
end Gacs.Paper.Frontier
