module

public import Gacs.Paper.Frontier.ReceiptCoilBill

/-! §18.1. Finite history of marked slots. A second use of the same stamp can be distinguished by its history without a physical tag. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Twelve
open Gacs.Paper.Uniform.Live.Mail.Drain
namespace Coil
open Spool.Mark ClearLine
set_option maxRecDepth 3200
set_option maxHeartbeats 700000

structure Sheet where
  mark : ℤ → Mark
  rate : ℤ → ℤ

structure Ready (d q : ℤ) (x : Lane) (b : Sheet) : Prop where
  chart : Chart d q x b.mark
  seq : Census d q b.mark b.rate

/-- Non-increasing ranks, exact debit for a single read-commit. -/
structure Changes (d q : ℤ) (x : Time → Lane) (u t : Time) (a b : Sheet) : Prop where
  mono : ∀ i, inside d q i → b.rate i ≤ a.rate i
  single : ∀ i, inside d q i → (∀ z, u ≤ z → z < t → x z i = x u i) →
    b.mark i = update d q i (a.mark i) (x t i) ∧
    b.rate i = a.rate i - gap d q (b.mark i) (a.mark i)

structure Log (d q : ℤ) (x : Time → Lane) (s : Time → Sheet) (lo v : Time) : Prop where
  data : ∀ u ∈ Set.Icc lo v, Ready d q (x u) (s u)
  moves : ∀ u t, lo ≤ u → u ≤ t → t ≤ v → Changes d q x u t (s u) (s t)

variable {d q i : ℤ} {x : Time → Lane} {s : Time → Sheet} {a b : Sheet} {lo u v t : Time}

theorem Ready.self (h : Ready d q (x t) a) (u : Time) : Changes d q x u t a a := by
  refine ⟨fun _ _ => le_rfl,?_⟩
  intro i on _
  exact ⟨(same d q i _ (h.chart.exactAt _ on)).symm,by rw [gap_self,sub_zero]⟩

theorem Changes.still (h : Changes d q x u t a b) (ready : Ready d q (x u) a)
    (on : inside d q i) (eq : ∀ z, u ≤ z → z ≤ t → x z i = x u i)
    (before : u ≤ t) : b.mark i = a.mark i ∧ b.rate i = a.rate i := by
  have closed : update d q i (a.mark i) (x t i) = a.mark i :=
    same d q i _ ((ready.chart.exactAt _ on).trans (eq t before le_rfl).symm)
  obtain ⟨label,rate⟩ := h.single _ on (fun z g y => eq z g y.le)
  rw [closed] at label
  rw [label,gap_self,sub_zero] at rate
  exact ⟨label,rate⟩

theorem Changes.thenStep (h : Changes d q x u v a b) (ready : Ready d q (x u) a)
    (before : u ≤ v) (step : v < t)
    {c : Sheet} (next : Changes d q x v t b c) : Changes d q x u t a c := by
  refine ⟨fun i on => le_trans (next.mono _ on) (h.mono _ on),?_⟩
  intro i on eq
  have hold := h.still ready on (fun z g y => eq z g (y.trans_lt step)) before
  have last := next.single i on (fun z l r =>
    (eq z (before.trans l) r).trans (eq v before step).symm)
  rwa [hold.1,hold.2] at last

def crossed (d q : ℤ) (a : Sheet) (y : Lane) : Sheet :=
  ⟨applyRow d q a.mark y,fun i => a.rate i - gap d q (applyRow d q a.mark y i) (a.mark i)⟩

theorem Ready.crossed (h : Ready d q (x u) a)
    (paid : ∀ n, inside d q n → Writes d q n a.mark (applyRow d q a.mark (x t) n))
    (shape : scopedRow q (x t)) (floor : ∀ ⦃i p⦄, x t i = some p → d ≤ p.home) :
    Ready d q (x t) (Coil.crossed d q a (x t)) ∧
      ∀ z, Changes d q x z t a (Coil.crossed d q a (x t)) := by
  refine ⟨⟨h.chart.apply paid shape floor,h.chart.advance paid h.seq⟩,fun _ =>
    ⟨fun i on => sub_le_self _ (h.chart.charged on (paid _ on)),fun _ _ _ => ⟨rfl,rfl⟩⟩⟩


end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
