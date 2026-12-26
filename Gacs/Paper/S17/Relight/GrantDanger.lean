module

public import Gacs.Paper.S17.Relight.GrantSupport

/-! §17.2. With all cells resident, only an unsealed grant edge
could call Die. The actual exposed marks and the prior 42-dwell
Watch history remove both remaining causes. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.Chain
open Eleven Twelve Thirteen Fourteen Fifteen Nineteen Seventeen Gap15
open scoped Classical ENNReal
noncomputable section
attribute [local instance] Gacs.Paper.Frontier.Shift.stored

variable {p : Design} {η : ℝ} {j : Stage p η} {x : ℤ} {k m h : ℕ}
  {a u t : Time} {dir : Bool}
namespace Band
variable (z : Band j x k a t)
include z

theorem linked_support (on : m < j.s.Q) (other : h < j.s.Q)
    (see : Gap15.near j.A (Nineteen.place j.s x m) dir = Nineteen.place j.s x h)
    (linked : siblings (plate j x t m) (plate j x t h) dir) :
    supportsAt (Control.cells (j.readControl (Nineteen.place j.s x m) t)) dir := by
  have l := z.owns _ on
  have r := z.owns _ other
  have peer := r.live t ⟨r.first,le_rfl⟩
  rw [←see] at peer
  obtain ⟨adj,read⟩ := j.contact_on (by rw [see];exact linked.2.2.2.1) (l.live _ ⟨l.first,le_rfl⟩) peer
    (l.tests _ ⟨l.first,le_rfl⟩)
  rw [see] at read
  let i := j.readControl (Nineteen.place j.s x m) t
  change i.side dir = j.cell (j.h (Nineteen.place j.s x h) t) at read
  refine ⟨⟨adj,?_⟩,fun _ => ?_⟩
  · change siblings (plate j x t m) (i.side dir).2.repair.toCell dir
    rw [read]; exact linked
  change (i.side dir).2.kind = .member
  rw [read]; exact r.live _ ⟨r.first,le_rfl⟩

/-- Any inside unsupported directional read in this whole occupied
row has to be looking across the one disputed edge. -/
theorem exposed_only (f : funded j.s) (on : m < j.s.Q)
    (missing : ¬supportsAt (Control.cells
      (j.readControl (Nineteen.place j.s x m) t)) dir)
    (raw : ¬Control.covered (plate j x t m) dir) :
    m = tipIndex k dir ∧ ¬joint j.A x t k := by
  have own := z.owns _ on
  have date : t ∈ Set.Icc a t := ⟨own.first,le_rfl⟩
  have mid : (m:ℤ) ≠ endAddr j.s dir := by
    intro eq
    apply raw
    refine Or.inl ⟨own.live _ date,?_⟩
    rw [endCell,index,z.pos f date on,Int.emod_eq_of_lt (by omega) (by exact_mod_cast on),eq]
  cases dir
  · cases m with
    | zero => exact False.elim (mid rfl)
    | succ m =>
      have n : ¬joint j.A x t m :=
        fun q => missing (z.linked_support on (Nat.lt_of_succ_lt on) (j.pitch_next x m).2
          (Thirteen.swap _ _ true q))
      have same : m = k := by by_contra g; exact n (z.others f date on g)
      subst m
      exact ⟨rfl,n⟩
  change (m:ℤ) ≠ (j.s.Q:ℤ)-1 at mid
  have next : m+1 < j.s.Q := by omega
  have n : ¬joint j.A x t m :=
    fun q => missing (z.linked_support on next (j.pitch_next x m).1 q)
  have same : m = k := by by_contra g; exact n (z.others f date next g)
  subst m
  exact ⟨rfl,n⟩

/-- No active death call, including post-grant Decay. This is a
test at an actual observed time. No status after this read is used. -/
theorem safe_call (f : funded j.s) (seed : Seed j x k a)
    (history : ∀ w ∈ Set.Icc a t, frontRow j x (atTime j.h w))
    (late : a+44*j.s.high ≤ t) (on : m < j.s.Q) :
    ¬Control.charged (j.readControl (Nineteen.place j.s x m) t) := by
  let y := Nineteen.place j.s x m
  let c := j.readControl y t
  have at₀ : a ≤ t := le_self_add.trans late
  have resident : c.center.2.kind = .member := (z.owns m on).live _ ⟨at₀,le_rfl⟩
  rintro (q|⟨r,q⟩|⟨r,miss,raw,weak⟩|⟨hot,r,miss⟩|⟨_,r,g,q⟩|⟨⟨r,q⟩,_⟩|old)
  · exact q.1 resident
  · exact Kind.noConfusion (resident.symm.trans q.1.1)
  · obtain ⟨eq,_⟩ := z.exposed_only f on miss (Control.purge_member _ resident raw)
    rcases weak with depth|non|⟨_,stale⟩
    · subst m; exact (z.wall f r late).2.not_ge depth
    · exact non resident
    exact (firstHalf (history t ⟨at₀,le_rfl⟩ m on).2).not_gt stale
  · have none : ¬supportsAt (Control.cells c) r := fun h => miss.2.1 h.1
    obtain ⟨eq,apart⟩ := z.exposed_only f on none miss.2.2
    subst m
    have stage : a+j.s.high ≤ t := by
      refine le_trans ?_ late
      have q : (1:Time)*j.s.high ≤ 44*j.s.high :=
        mul_le_mul_of_nonneg_right (by norm_num) zero_le
      rw [one_mul] at q
      exact add_le_add_right q _
    exact Bool.false_ne_true ((z.lip_cold f seed apart stage history r).symm.trans hot)
  · have l := q.1.2.2.1.1
    rw [Fourteen.intended,q.1.2.2.2.1] at l
    change stronger r (Fourteen.ext g (!r)) c.center.2.kind at l
    rw [resident] at l
    cases g <;> cases r <;> simp [stronger,Fourteen.ext,Kind.strength] at l
  · exact Kind.noConfusion (resident.symm.trans q)
  exact old.1.2.1 resident
end Band
end
end Gacs.Paper.Frontier.Stage.Chain
