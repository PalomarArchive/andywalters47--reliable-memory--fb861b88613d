module

public import Mine.ShoreCore

/-! `NearReachCore` from one quiet run. An opening that reaches an end has at most 42 pitches, and without losses each
pitch arrives at most once. So a run of 87 slots in which every clause of `NearReachCore` other than the arrivals holds
contains two still windows in a row. A count of bad slots would ask more: a timer runs out within 60 slots, so an opening
that stays open for long is hit again and again, and only the run matters. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {a v : Time}

namespace RecoveryWindow
variable {e : j.RecoveryWindow} {r : Rims j.s}

/-- 86 windows in a row without a loss: two neighbouring ones have no arrival, wherever the opening is. -/
theorem still_pair {s : ℕ → Time} (mono : Monotone s)
    (none : ∀ k, r.L ≤ k → k < r.R → ¬fell j e.y k (s 0) (s 86)) :
    ∃ i ≤ 42, ¬e.arrival r (s (2*i)) (s (2*i+1)) ∧ ¬e.arrival r (s (2*i+1)) (s (2*i+2)) := by
  by_contra! all
  have some' (i : ℕ) (hi : i ≤ 42) : ∃ n, 2*i ≤ n ∧ n ≤ 2*i+1 ∧ e.arrival r (s n) (s (n+1)) := by
    by_cases one : e.arrival r (s (2*i)) (s (2*i+1))
    · exact ⟨2*i,le_rfl,by omega,one⟩
    exact ⟨2*i+1,by omega,le_rfl,all i hi one⟩
  choose! N low high come using some'
  choose! K lo hi off t date on using come
  have apart {i q : ℕ} (lt : i < q) (hq : q ≤ 42) : K i ≠ K q := by
    intro same
    have il : i ≤ 42 := by omega
    have h₀ := high i il
    have h₁ := low q hq
    have h₂ := high q hq
    apply off q hq
    rw [←same]
    exact stays_member (none _ (lo i il) (hi i il))
      ((mono (Nat.zero_le (N i))).trans (date i il).1.le)
      ((date i il).2.trans (mono (by omega))) (mono (by omega)) (on i il)
  have inj : Set.InjOn K (Finset.range 43 : Finset ℕ) := by
    intro i hi' q hq eq
    have a := Finset.mem_range.mp (Finset.mem_coe.mp hi')
    have b := Finset.mem_range.mp (Finset.mem_coe.mp hq)
    rcases lt_trichotomy i q with c|c|c
    · exact absurd eq (apart c (by omega))
    · exact c
    exact absurd eq.symm (apart c (by omega))
  have size := Finset.card_le_card_of_injOn (t:=Finset.Ico r.L r.R) K
    (fun i hi' => by
      have a := Finset.mem_range.mp (Finset.mem_coe.mp hi')
      exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨lo i (by omega),hi i (by omega)⟩)) inj
  have width := r.ends
  rw [Finset.card_range,Nat.card_Ico] at size
  unfold delta at width
  omega

/-- What `NearReachCore` asks of an opening apart from the arrivals, in the 87 slots from m on. -/
structure ReachRun (e : j.RecoveryWindow) (r : Rims j.s) (v : Time) (m : ℕ) : Prop where
  room : m ≤ 900
  /-- no pitch of the opening is lost in the run -/
  quiet : ∀ i ≤ 86, ¬e.hit r v (m+i)
  /-- no colony with its centre close to the reached end has a member in the opening -/
  core : ∀ i ≤ 84, e.EndCore r (slot j v (m+i)+3700*j.s.high) (slot j v (m+i+2)+3700*j.s.high)
  rim : ∀ i ≤ 84, ¬j.RimLate e.y (slot j v (m+i)+3700*j.s.high) (slot j v (m+i+2)+3700*j.s.high)
  turned : ∀ i ≤ 84,
    (∀ t ∈ Set.Icc (j.observeAt (slot j v (m+i)) r) (j.warmEnd (slot j v (m+i)) r), ∀ k, k+1 < j.s.Q →
      joint j.A e.y t k) →
      j.EndTurned e.y r (j.observeAt (slot j v (m+i)) r) (j.warmEnd (slot j v (m+i)) r)

theorem ReachRun.pick {m : ℕ} (h : e.ReachRun r v m) (seen : e.planted r a (slot j v (m+87)+3700*j.s.high)) :
    ∃ i ≤ 84, e.Still r a v (m+i) ∧ e.Still r a v (m+i+1) := by
  have loss (k : ℕ) (lk : r.L ≤ k) (kr : k < r.R) : ¬fell j e.y k (slot j v m) (slot j v (m+87)) :=
    unhit (fun i hi => h.quiet i (by omega)) lk kr
  have late (n : ℕ) : slot j v n+3700*j.s.high ≤ slot j v (n+1) := by
    rw [slot_step]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have mono : Monotone fun q => slot j v (m+q)+3700*j.s.high :=
    fun x y xy => add_le_add_left (slot_mono j v (by omega)) _
  obtain ⟨i,hi,one,two⟩ := still_pair (e:=e) (r:=r) mono
    (fun k lk kr bad => loss k lk kr (fell_mono le_self_add (late (m+86)) bad))
  have still (q : ℕ) (hq : q ≤ 85) (same : ¬e.arrival r (slot j v (m+q)+3700*j.s.high) (slot j v (m+q+1)+3700*j.s.high)) :
      e.Still r a v (m+q) :=
    ⟨fun k g u hu => seen k g u ⟨hu.1,hu.2.trans (add_le_add_left (slot_mono j v (by omega)) _)⟩,
      fun k lk kr bad => loss k lk kr (fell_mono ((slot_mono j v (by omega)).trans le_self_add)
        ((late (m+q+1)).trans (slot_mono j v (by omega))) bad),same⟩
  exact ⟨2*i,by omega,still (2*i) (by omega) one,still (2*i+1) (by omega) two⟩
end RecoveryWindow
end
end Gacs.Paper.Frontier.Stage

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15 Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false

/-- NOT PROVED. `NearReachCore` with its clauses asked in one run of 87 slots, and without the clause on arrivals. -/
def NearReachRun : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → nearTipL e → ¬e.lit v →
      ¬offEnds e → ¬brink e → ∃ r' : Rims j.s, e.nearClear r' ∧ (r'.L = 0 ∨ r'.R = j.s.Q) ∧ e.Snug r' ∧
        ∃ m, e.planted r' a (slot j v (m+87)+3700*j.s.high) ∧ e.ReachRun r' v m

theorem near_core_of_run (h : NearReachRun) : NearReachCore := by
  intro g j init e req i v a b r rem tip dark off near
  obtain ⟨r',clear,edge,snug,m,seen,run⟩ := h g j init e req rem tip dark off near
  obtain ⟨i,hi,one,two⟩ := run.pick seen
  exact ⟨r',clear,edge,snug,m+i,by have := run.room; omega,one,two,run.core i hi,run.rim i hi,run.turned i hi⟩
end
end Gacs.Paper.Frontier.GTargets
#print axioms Gacs.Paper.Frontier.GTargets.near_core_of_run
