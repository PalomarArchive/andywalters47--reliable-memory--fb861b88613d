module

public import Gacs.Paper.S17.RidgeSeam
public import Gacs.Paper.S17.Lead
public import Gacs.Paper.S17.RidgeReceipt

/-! §17.2. Account for both invisible reads before an actual member grant. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}
variable {r : Bool} {y : ℤ} {u : Time} {n : ℕ}

/-- No newly activated member is already within three counts of March.
The bound deliberately uses only the common lower bound on fresh timers. -/
theorem activation_margin {s : Level} {input : Ten.Input (Control.S s)} {z : Control.D s}
    (p : Control.Follows input z) (inactive : input.center.2.kind = .latent)
    (live : z.kind = .member) : 3 < z.marchWait.val := by
  have idle : ¬Control.continuing input (Control.change input) :=
    fun h => h.1.2 inactive
  obtain ⟨v,rfl⟩ := p.on (by simp [live])
  rw [put_march,Control.assembled]
  simp only [ite_eq_right idle]
  rw [Control.startMarch]
  split <;> decide

/-- A real service grant supplies a full fresh timer and two invisible
reads on the recipient position, whichever neighbor actually issued it. -/
theorem wake_dates (f : funded j.s) (u₀ : t ≤ b)
    (front : FrontTests j.A x u b) (lt : u < t) (short : t < u+j.A.M.P.upper)
    (call : Ingress j.A x u t r) (live : member j.A x t) :
    3 < (j.countAt x t).val ∧
      ∀ z, t < z+2*j.A.M.P.upper → z < t → ¬seenLetter j.M.L (j.A.h x z) := by
  let P := j.protocol f
  obtain ⟨_,clean,_⟩ := past_ready front lt u₀ lt.le short
  obtain ⟨latent,due,_,_,_⟩ := call.issued live P.heal
  have dim := preceding P.wait j.ground clean latent due call.2.2.2 P.ratio
  exact ⟨activation_margin (j.physical (atTime j.A.h u) x _ call.1) latent live,
    fun z l h => dim z (lt.trans l) h⟩

/-- The actual birth is a switch, so no command can bypass the
fresh initial countdown by reading on the preceding lifetime. -/
theorem active_start (count : 3 < (j.countAt x a).val)
    (born : switch j.A.h x a) : j.OpeningClock x r a b :=
  ⟨.inr count,fun _ time _ call past => False.elim (call.stable a past time.1 born)⟩

/-- An interior old member next to a dark recipient has a real mark
at the installation date and no pending command can change its age. -/
theorem prior_start (run : MemberRun j.A x a b) (late : a + 2*j.A.M.P.upper ≤ t)
    (bound : t ≤ b) (inside : ¬endCell r (j.A.F (j.A.h x t)).toHead)
    (blind : ∀ z, t < z+2*j.A.M.P.upper → z < t →
      ¬seenLetter j.M.L (j.A.h (near j.A x r) z))
    (f : funded j.s) :
    j.OpeningClock x r t b ∧ j.outstanding x r t b := by
  have after : a ≤ t := le_self_add.trans late
  obtain ⟨i,first,prior,lag,write⟩ := (run.until after bound).latest late
  have live (v) (ts : v ∈ Set.Icc a b) : (j.A.F (j.A.h x v)).kind.live := by
    rw [show (j.A.F (j.A.h x v)).kind = .member from run.live _ ts]
    trivial
  have earlier : ¬endCell r (j.A.F (j.A.h x i)).toHead := by
    unfold endCell index at inside ⊢
    change ¬(j.markAt x i).addr.val % (j.s.Q:ℤ) = endAddr j.s r
    rw [j.stored f run first (prior.le.trans bound), ←j.stored f run after bound]
    exact inside
  have marked := (marked_donor (j:=r) j.memberUpdates write
    (run.live _ ⟨first,prior.le.trans bound⟩) (live _ ⟨after,bound⟩)
    earlier (blind i lag prior)).1
  have old (v) (time : v ∈ Set.Ioc t b) (u) (call : PhysicalRead j.A x u v) (u₀ : u < t) :=
    blind u ((time.1.trans call.short).trans_le
      (add_le_add_right (le_trans le_add_self (two_mul _).ge) _)) u₀
  refine ⟨⟨Or.inl marked,old⟩,?_⟩
  intro v time u call u₀ change
  have eq := call.held t u₀.le time.1
  have m : (j.A.F (j.A.h x u)).kind = .member := by
    rw [←eq]
    exact run.live _ ⟨after,bound⟩
  have n : ¬endCell r (j.A.F (j.A.h x u)).toHead := by rwa [←eq]
  have pin : (j.A.F (j.A.h x u)).frozen.val ≠ 0 := by rwa [←eq]
  have core := (marked_donor j.memberUpdates call.called m (live v ⟨after.trans time.1.le,time.2⟩)
    n (old _ time _ call u₀)).2 pin
  exact (change core.2.2.2).elim

end Stage

end
end Gacs.Paper.Frontier
