module

public import Cut22.Result
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Seventeen.Locus Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {a b s t u v w T : Time}
  {i k n m N : ℕ} {x y z O : ℤ} {c : Bool}

/-- The pitches are numbered outwards. Only the last three in front of the
cut need a real birth record. Either side may have been the donor. -/
structure GateTrack (j : Stage p d) (O : ℤ) (c : Bool) (v A T : Time)
    (atP : ℕ → ℤ) (g N : ℕ) : Prop where
  first : 3 ≤ g
  final : g ≤ N
  early : v ≤ A+33*j.s.high
  orient : ∀ m, Gap15.near j.A (atP (m+1)) c = atP m
  outer : ∀ m, Gap15.near j.A (atP m) (!c) = atP (m+1)
  seen : ∀ τ ∈ Set.Icc A (A+2*j.s.high), Fifteen.tested j.A ⟨atP (g-1),τ⟩ ∧
      Fourteen.guard j.A.M j.A.h (atP (g-1)) τ true
  born : ∀ m, g ≤ m+2 → m ≤ N → ∀ t, A+3*j.s.high ≤ t → t ≤ T →
      belonging j.A O (atP m) t → ∃ dir u w,
        Locus.Taken j.A (atP m) (A+3*j.s.high) t O u w dir ∧
        belonging j.A O (Gap15.near j.A (atP m) dir) u ∧ j.rested (atP m) w ∧
        (dir ≠ c → m < N)
  pen : ∀ u, v+66*j.s.high ≤ u → u ≤ T →
    (∀ t ∈ Set.Icc (v+22*j.s.high) u, ¬belonging j.A O (atP g) t) →
    ∃ I : Set ℤ, atP (g-1) ∈ I ∧
      Nonempty (SidePen j.fields I c O (v+20*j.s.high) (v+22*j.s.high) u)

namespace GateTrack
variable {A : Time} {atP : ℕ → ℤ} {g : ℕ}

/-- All three sites would have to be latent during the same two dwells,
even when their births were read with different phases. -/
private theorem pay (r : j.rested x w) (begin₀ : A+3*j.s.high ≤ w)
    (end₀ : w ≤ A+100*j.s.high) (τ : Time) (hτ : τ ∈ Set.Icc A (A+2*j.s.high)) :
    j.sleeps x τ := by
  have ratio : 1000000*j.s.high ≤ 1000071*j.s.low := by
    change 1000000 * (↑(upper j.s.plan.R j.s.n):Time) ≤ 1000071 * ↑(lower j.s.plan.R j.s.n)
    exact_mod_cast j.s.plan.tight j.s.n
  have up : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  obtain ⟨B,fee,rest⟩ := r
  have cost : 100*j.s.high ≤ 131*j.s.low := by
    simp only [←NNReal.coe_le_coe,NNReal.coe_mul,NNReal.coe_ofNat] at ratio ⊢
    linarith [(j.s.low).coe_nonneg]
  have start : B ≤ A := le_of_add_le_add_right ((add_le_add_right cost B).trans (fee.trans end₀))
  exact rest τ ⟨start.trans hτ.1, (hτ.2.trans_lt (add_lt_add_right (mul_lt_mul_of_pos_right
    (by norm_num : (2:Time)<3) up) _)).trans_le begin₀⟩

set_option maxHeartbeats 1000000 in
theorem safe (door : GateTrack j O c v A T atP g N) (f : funded j.s)
    (open₀ : A+3*j.s.high ≤ v+22*j.s.high) (lower : g ≤ n) (upper₀ : n ≤ N)
    (start : A+3*j.s.high ≤ t) (last : t ≤ T) :
    ¬belonging j.A O (atP n) t := by
  have tick : 0 < j.s.low/4 := div_pos (limits j.s).2.2.1 (by norm_num)
  have front := door.first
  have back := door.final
  have near1 : Gap15.near j.A (atP g) c = atP (g-1) := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ g by omega)] using door.orient (g-1)
  have near2 : Gap15.near j.A (atP (g-1)) c = atP (g-2) := by
    simpa only [show g-2+1 = g-1 by omega] using door.orient (g-2)
  have next2 : Gap15.near j.A (atP (g-1)) (!c) = atP g := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ g by omega)] using door.outer (g-1)
  have all (l : ℕ) : ∀ t, A+3*j.s.high ≤ t → t ≤ T → t < (l:Time)*(j.s.low/4) →
      ∀ m, g ≤ m → m ≤ N → ¬belonging j.A O (atP m) t := by
    induction l with
    | zero => intro t _ _ h; simp at h
    | succ l ih =>
      intro t st hi bound m lo stop who
      obtain ⟨dir,u,w,birth,par,rest,more⟩ := door.born m (by omega) stop t st hi who
      have prev : u ≤ w := le_self_add.trans birth.read
      have ut := prev.trans birth.latest
      have earlier : u < (l:Time)*(j.s.low/4) := by
        rw [Nat.cast_succ,add_mul,one_mul] at bound
        exact lt_of_add_lt_add_right (birth.read.trans_lt (birth.latest.trans_lt bound))
      by_cases dr : dir = c
      swap
      · obtain rfl : dir = !c := by cases dir <;> cases c <;> simp_all
        rw [door.outer] at par
        exact ih u birth.first.le (ut.trans hi) earlier _ (by omega) (more dr) par
      subst dir
      rcases eq_or_lt_of_le lo with rfl|later
      swap
      · have h : Gap15.near j.A (atP m) c = atP (m-1) := by
          simpa only [Nat.sub_add_cancel (show 1 ≤ m by omega)] using door.orient (m-1)
        rw [h] at par
        exact ih u birth.first.le (ut.trans hi) earlier _ (by omega) (by omega) par
      rw [near1] at par
      rcases le_or_gt (v+66*j.s.high) u with late|soon
      · obtain ⟨I,inside,⟨pen⟩⟩ := door.pen u late (ut.trans hi) (fun w h => ih w (open₀.trans h.1)
          (h.2.trans (ut.trans hi)) (h.2.trans_lt earlier) g le_rfl back)
        have issued := (birth.grant.issued (birth.kept w ⟨le_rfl,birth.latest⟩).2 (j.protocol f).heal).2.2.2.1
        rw [near1] at issued
        exact pen.no_wish inside (by change v+22*j.s.high+44*j.s.high ≤ u; rw [add_assoc,←add_mul]; norm_num; exact late)
          le_rfl par.2 issued par.1
      have finish : w ≤ A+100*j.s.high := by
        calc w ≤ u+j.s.high := birth.early.le
             _ ≤ v+66*j.s.high+j.s.high := add_le_add_left soon.le _
             _ ≤ A+33*j.s.high+66*j.s.high+j.s.high := by gcongr; exact door.early
             _ = A+100*j.s.high := by ring
      obtain ⟨dir₂,u₂,w₂,b₂,p₂,r₂,_⟩ := door.born (g-1) (by omega) (by omega) u birth.first.le (ut.trans hi) par
      have earlier₂ := (le_self_add.trans b₂.read).trans b₂.latest
      by_cases dr : dir₂ = c
      swap
      · obtain rfl : dir₂ = !c := by cases dir₂ <;> cases c <;> simp_all
        rw [next2] at p₂
        exact ih u₂ b₂.first.le (earlier₂.trans (ut.trans hi)) (earlier₂.trans_lt earlier) g le_rfl back p₂
      subst dir₂
      rw [near2] at p₂
      obtain ⟨_,_,w₀,b₀,_,r₀,_⟩ := door.born (g-2) (by omega) (by omega) u₂ b₂.first.le
        (earlier₂.trans (ut.trans hi)) p₂
      have slept₂ := pay r₂ (b₂.first.le.trans (le_self_add.trans b₂.read))
        (b₂.latest.trans (prev.trans finish))
      have slept₀ := pay r₀ (b₀.first.le.trans (le_self_add.trans b₀.read))
        (b₀.latest.trans (earlier₂.trans (prev.trans finish)))
      have slept := pay rest (birth.first.le.trans prev) finish
      refine j.no_sleep slept₂ ?_ le_rfl (fun τ l h => door.seen τ ⟨l,h⟩)
      intro d
      by_cases h : d = c
      · rw [h,near2]; exact slept₀
      have h' : d = !c := by cases d <;> cases c <;> simp_all
      rw [h',next2]
      exact slept
  obtain ⟨l,hl⟩ := Archimedean.arch (t+j.s.low/4) tick
  rw [nsmul_eq_mul] at hl
  exact all l t start last ((lt_add_of_pos_right _ tick).trans_le hl) n lower upper₀

end GateTrack
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow

