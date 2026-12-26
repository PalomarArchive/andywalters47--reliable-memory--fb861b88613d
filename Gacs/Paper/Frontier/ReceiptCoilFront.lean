module

public import Gacs.Paper.Frontier.ReceiptCoilSender

/-! §18.4. A vacant head forces a clean sender bank at that instant. The arm and receiving bank may retain previous waves. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Live.Mail Live.Mail.Drain
namespace Coil
open ClearLine Spool.Mark
set_option maxRecDepth 3200
set_option maxHeartbeats 600000
variable {s : Level} {S D : Type} {A : Scene s S D} {lo hi u v t w z : Time}
  {axis : ℤ → ℤ} {takeAt : ℤ → S → Option Token} {p b m : Token}
  {d q i y : ℤ} {book : Time → Sheet}
local notation "L" => lane A axis takeAt
local notation "H" => A.M.P.upper

variable {x : Lane} {z₀ : ℤ → Mark} (c : Chart d q x z₀)
include c

theorem Chart.clearRear {i : ℤ} (on : d ≤ i) (short : i+1 < q)
    (free : z₀ (i+1) = hollow (i+1)) : z₀ i = hollow i := by
  have start := c.start
  have edge := c.front (i:=i) ⟨on,by omega⟩ (by omega)
  have low := limits (c.valid (i:=i) ⟨on,by omega⟩)
  rw [free] at edge
  cases h : z₀ i with
  | hollow j =>
    rw [h] at edge low
    simp only [label] at low
    simp only [fits] at edge
    rw [show j=i by omega]
  | ink p =>
    rw [h] at edge low
    simp only [label] at low
    simp only [fits] at edge
    omega

theorem Chart.clean {i : ℤ} (on : d ≤ i) (near : i<q) (initial : x (q-1)=none) :
    x i = none := by
  have pos := c.start
  have more := c.size
  have known {h : ℤ} (above : i ≤ h) (up : h<q) : z₀ h = hollow h := by
    generalize dist : (q-1-h).toNat = n
    induction n generalizing h with
    | zero =>
      have eq : h = q-1 := by omega
      subst h
      have range : inside d q (q-1) := ⟨by omega,by omega⟩
      obtain ⟨m,value⟩ := c.empty range initial
      have valid := c.valid range
      rw [value] at valid
      exact value.trans (congrArg Spool.Mark.hollow (valid.2.2.2 (by omega)))
    | succ n ih =>
      exact c.clearRear (by omega) (by omega) (ih (h:=h+1) (by omega) (by omega) (by omega))
  rw [←c.exactAt i ⟨on,by omega⟩,known le_rfl near]
  rfl

theorem Chart.tip (free : x (q-1)=none) (tag : x q=some p) :
    p.home=d ∧ z₀ (q-1)=hollow (q-1) := by
  have pos := c.start
  have more := c.size
  have on : inside d q (q-1) := ⟨by omega,by omega⟩
  obtain ⟨m,z⟩ := c.empty on free
  have rel := c.front on (by omega)
  rw [sub_add_cancel,z,c.letter ⟨by omega,by omega⟩ tag] at rel
  simp only [fits] at rel
  exact ⟨by omega,z.trans (congrArg Spool.Mark.hollow (by omega))⟩

omit c in
theorem Relay.headReady (a : Relay A axis takeAt lo hi d q book)
    (start : lo ≤ w) (late : readyAt q w H ≤ t) (last : t ≤ hi)
    (openAt : L w (q-1)=none) (free : L t (q-1)=none)
    (steady : ∀ u, w ≤ u → u ≤ t → L u (q-1)=none) :
    lamp q (q-1) (L t) := by
  have wt : w ≤ t := le_self_add.trans late
  have st := a.log.data t ⟨start.trans wt,last⟩
  have pos := st.chart.start
  have more := st.chart.size
  refine .inl ⟨by omega,st.chart.clean (by omega) (by omega) free,?_⟩
  rw [sub_add_cancel]
  cases seen : L t q with
  | none => exact .inl rfl
  | some p =>
    right
    obtain ⟨home,mark⟩ := st.chart.tip free seen
    refine ⟨p,rfl,?_⟩
    by_contra bad
    have ceiling := (a.front start (wt.trans last)).cleared late last seen (by omega)
    have rate := st.seq (q-1) (by omega) (by omega)
    rw [sub_add_cancel,mark,st.chart.letter ⟨by omega,by omega⟩ seen] at rate
    have eq : (book t).rate (q-1) = (book w).rate (q-1) :=
      ((a.log.moves _ _ start wt last).still (a.log.data _ ⟨start,wt.trans last⟩)
        (i:=q-1) ⟨by omega,by omega⟩ (fun u l r => (steady u l r).trans openAt.symm) wt).2
    simp only [gap] at rate
    omega


end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
