module

public import Gacs.Paper.Frontier.WorkBandStageReal

/-! §19.5. The decoder’s answer lives from the last pulse through the staging reads. This proves the encoder has the right input, including the zero padding, on the same physical trace. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


namespace Cycle
open Stage.Pending Loading


open Live.Parity.Height Live.Recover
open scoped Control
variable {installed : Literal (Receiver.plan 305) 128} {g : Goal} {K : ℕ}
    (a : Assembly.Sized g K installed) {δ : ℝ} (j : Stage a.design δ)
    {floorAge topAge : ℕ} (b : Serving.Deck j o lo hi pivot floorAge)

namespace Legal
variable {d : ℕ} {c : ℕ → ℕ → Time} {h : Fin 6} {u' : Fin 3}

theorem offTail (v : Fin 3) (h : Fin 6)
    (after : endRead s h v ≤ d) (before : d < writeAge s h v)
    (pay : 400000000 ≤ s.plan.R) :
    silentAt Receiver.program ((localVisit s i).compute (Live.clock s d)) 36 := by
  have early : startRead s h v ≤ d := by unfold endRead readAge at after;omega
  have late : d-startRead s h v < (localVisit s 0).code := by rw [adjacent] at before;omega
  have op := readVisit s i h v pay late
  rw [Nat.add_sub_of_le early] at op
  unfold localVisit
  dsimp only at op
  rw [op]
  refine ⟨rfl,rfl,?_⟩
  change Systematic.quiet
    (Ribbon.requested s (bank h) Slot.decoded (d-startRead s h v) i) 36
  have over : 2*s.Q + 3*jobCost s ≤ d-startRead s h v := by
    unfold endRead readAge at after;omega
  rw [Ribbon.requested,Receiver.chosen (bank_small h) (by decide : Slot.decoded < 30),
    Int.toNat_natCast,Receiver.after over]
  exact ⟨rfl,rfl⟩

include b

theorem keepDecoded (h : Fin 6) (v : Fin 3) (site : i < j.s.Q) :
    Serving.fixed j o lo hi i (endRead j.s h v) (pulseStart j.s h v) (Serving.pin j 36) := by
  obtain ⟨_,upper,limit⟩ := stageEdges a j b h v
  have start := (passBounds a j h v).1
  apply quietWindow a j b site (by unfold Systematic.watch;decide)
    (start.trans (Nat.le_add_right _ _)) (by omega)
  intro d old late
  by_cases l : d < writeAge j.s h v
  · exact offTail v h old l b.room
  rw [writeVisit j.s h v b.room (le_of_not_gt l) (by omega)]
  exact bufferIdle v i (by unfold pulseStart Pulse.endAge at late;omega)

variable (obs : Serving.Bounded j o lo hi c floorAge topAge)
include obs
set_option maxRecDepth 2800 in
theorem stagedWord (h : Fin 6) (v : Fin 3)
    (bottom : floorAge ≤ readAge j.s h v)
    (top : pulseStart j.s h v ≤ topAge) :
    Ribbon.laidOut j.s
      (Ribbon.readBand (a.headerWidth j.n) (bank h) (Serving.snap j o c (readAge j.s h v)))
      (Serving.trace j o c (pulseStart j.s h v)) 0 := by
  intro i fits
  have site : i < j.s.Q := by
    have u : (checks j.s + 8)*(54*j.s.P) ≤ j.s.Q := Height.header j.s a.scale
    rw [add_mul] at u
    omega
  obtain ⟨start,upper,limit⟩ := stageEdges a j b h v
  have pay : writeAge j.s h v ≤ pulseStart j.s h v := Nat.le_add_right _ _
  have spans := passBounds a j h v
  obtain ⟨l₀,l₁,l₂,l₃⟩ := between a j h v
  have path := l₀.trans l₁
  have span : endRead j.s h v ≤ pulseStart j.s h v := by omega
  have pos := (stages j.s).1
  obtain ⟨date,_,q,lo',call,old⟩ := obs.cut i site _ (bottom.trans (l₁.trans span)) top
  have read : writeAge j.s h v ≤ heightAt j o i q := by
    unfold pulseStart Pulse.endAge at old;omega
  have stamp := stageActual a j b h v site lo' date.2 call read (by omega)
  rw [Serving.trace,Nat.mul_zero,add_zero,Serving.snap,
    ite_eq_left (by unfold Pulse.own Header.prepared;omega),stamp]
  change _ = Upper.readBit (n:=wordLength j.s) (Ribbon.normalized _ (bank h)
    (Serving.snap j o c (readAge j.s h v))) i
  have word : i ≤ Desk.stem Access.fixed j.s ↔ i < wordLength j.s := Nat.lt_succ_iff.symm
  unfold Upper.readBit
  by_cases part : i < wordLength j.s
  · rw [ite_eq_left (word.mpr part),dite_eq_left part]
    have right := date.2
    have before := Serving.beforeAt b obs site (bottom.trans l₁) (span.trans top)
      (show q ∈ Set.Icc lo hi from ⟨lo'.le,call.before.le.trans right⟩)
      (by have := spans.2;omega)
    have keep := Serving.unchanged b obs site (bottom.trans l₁) top
      (keepDecoded a j b h v site) before call.before.le span
    have value := readInto a j b obs h v bottom (span.trans top) ⟨i,part⟩
    rw [Serving.snap,ite_eq_left (show Pulse.own (Live.low Slot.decoded) from Or.inl (by decide))] at value
    exact keep.trans value
  rw [ite_eq_right (mt word.mp part),dite_eq_right part]

end Legal
end Cycle

end
end Gacs.Paper.Frontier.WorkBand


