module

public import Gacs.Paper.Frontier.DuetLatest

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}

namespace FirstInk
variable {x X : ℤ} {p q : Time} {n : ℕ}

/-- Local form of Splice.ancestor. Only the actual grant date,
or the sampled date 500QH prior to the member, is needed. -/
theorem sourceOfGap {r : MachineStage g} (funds : funded r.s)
    (area : Survey r o v b) (initial : AfterGap (g:=g) r o x b)
    (cost : b = v+600*(r.s.Q:Time)*r.s.high)
    (after : v+r.s.high < t) (earlier : t < b)
    (bound : b+r.s.high ≤ t+512*r.s.Q*r.s.high) :
    Twelve.colony x (atCell r.A ⟨x,t⟩).toHead = o ∧
      Mature (atCell r.A ⟨x,t⟩) (768*r.s.Q) ∧ beforeFinish (atCell r.A ⟨x,t⟩) := by
  obtain ⟨i,site,rfl⟩ := spot initial.1
  let y := pitch r o i
  have tape := area i site
  have col := strip_scan (r:=r.r) (c:=r.c) (M:=r.M)
    rfl rfl rfl rfl r.ground tape.dry tape.old tape.span y (by simp [y])
  have clean : Locus.Column.unbroken r.A y v b := by
    by_contra hit
    have lag := tape.span.trans (add_le_add_right
      (le_self_add.trans (inside_full r.s) : reachSpan r.s ≤ attribSpan r.s) _)
    have slack := (r.protocol funds).table.budget.safeAge
      (show budgetJ r.s ≤ splitYears + 2*lossJ r.s by unfold lossJ;omega)
    obtain ⟨u,w,j,g⟩ := col.broken (r.table funds) r.orders
      (within_J lag) slack initial.1 hit
    have early := (lt_add_of_pos_right u (div_pos (limits r.s).2.2.1
      (by norm_num : (0:Time)<4))).trans_le (g.read.trans g.latest)
    exact initial.2 _ _ early (by rw [cost]; exact add_le_add_left g.first.le _) (g.parent (r.table funds) col)
  have l : v ≤ t := le_self_add.trans after.le
  have seen := r.see tape (x:=y) (by simp [y]) l earlier.le
  have final := r.see tape (x:=y) (by simp [y]) (l.trans earlier.le) le_rfl
  have h := initial_segment col (r.table funds) clean initial.1 after earlier.le
  obtain ⟨calls⟩ := h.history col after le_rfl seen tape.span
  have fresh : (atCell r.A ⟨y,t⟩).kind ≠ .member := by
    intro m
    exact initial.2 _ _ earlier (by rw [cost];exact add_le_add_left l _)
      (h.current col (r.table funds) after le_rfl final seen m).1
  have paid := price calls bound
  exact ⟨h.colony col (r.table funds) after le_rfl final,
     ⟨h.2.2 t ⟨le_rfl,earlier.le⟩,fresh,(calls.old (r.table funds) fresh initial.1.2).trans
      (Nat.add_le_add_left paid _)⟩,calls.prior_role (r.table funds) fresh initial.1.2⟩

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

