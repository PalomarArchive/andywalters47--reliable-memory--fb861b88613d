module

public import Gacs.Paper.Frontier.ReceiptCoilScore

/-! §18.1. Consecutive receipts with proof-only integer ranks settle all pending debits exactly. -/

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

variable {d q i : ℤ} {x y : Lane} {r : ℤ → Mark} {c : Mark} {score : ℤ → ℤ}

def Census (d q : ℤ) (r : ℤ → Mark) (score : ℤ → ℤ) : Prop :=
  ∀ i, d ≤ i → i+2 < 2*q → score (i+1) = score i + gap d q (r i) (r (i+1))

theorem beginCensus (r : ℤ → Mark) (d q : ℤ) : ∃ score, Census d q r score := by
  let weights := fun n : ℕ => gap d q (r (d+n)) (r (d+n+1))
  refine ⟨fun i => ∑ n ∈ Finset.range (i-d).toNat, weights n, ?_⟩
  intro i before _
  dsimp only
  rw [show (i+1-d).toNat=(i-d).toNat+1 by omega,Finset.sum_range_succ]
  unfold weights
  rw [show d+((i-d).toNat:ℤ)=i by omega]

theorem Chart.charged (h : Chart d q x r) (on : inside d q i)
    (pay : Writes d q i r c) : 0 ≤ gap d q c (r i) := by
  by_cases far : i+2<2*q
  · exact gap_step (h.valid on) pay.valid ⟨_,pay.west far⟩
  have low := h.start
  have value := h.size
  have bot : d < i := by omega
  have east := pay.east bot
  have old := limits (h.valid on)
  have new := limits pay.valid
  rcases east.2.2 with rfl|⟨_,⟨p,rfl,prev|⟨_,bad⟩⟩|⟨p,before,rfl⟩⟩
  · rw [gap_self]
  · have rel := h.back on bot
    rw [prev] at rel
    cases eq : r i with
    | ink b =>
      simp only [gap,label] at new ⊢
      rw [eq] at old
      simp only [label] at old
      split <;> omega
    | hollow n =>
      rw [eq] at rel
      simp [gap,label,show p.home=n from rel]
  · rw [bad] at old
    simp only [label] at old
    omega
  rw [before] at old ⊢
  simp only [gap,label] at old new ⊢
  split <;> omega

theorem Chart.advance (h : Chart d q x r)
    (paid : ∀ n, inside d q n → Writes d q n r (applyRow d q r y n))
    (cs : Census d q r score) :
    Census d q (applyRow d q r y) (fun i => score i - gap d q (applyRow d q r y i) (r i)) := by
  intro i low far
  have on : inside d q i := ⟨low,by omega⟩
  have nxt : inside d q (i+1) := ⟨by omega,by omega⟩
  have left := paid i on
  have right := paid (i+1) nxt
  have west := left.west far
  have east := right.east (by omega)
  rw [add_sub_cancel_right] at east
  have both := commute h.size far (h.valid on) west east
  have x1 := westGap h.size far (h.valid on) (h.valid nxt) (h.front on far) west
    (fun _ was stop => h.headOnly on left was stop)
  have x2 := eastGap h.start h.size low far west.1 (h.valid nxt) west.2.1 both.2
    (fun _ was out => h.fillAt nxt right was out)
  have x3 := cs _ low far
  dsimp only
  omega


end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

