module

public import Gacs.Paper.Uniform.LiveScalarContinuation

/-! §19.11. At the opening of each of the three paid encoding windows the result bank contains the gated draw: the coin at the stem address and zero elsewhere. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Scalar
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n k j r : ℕ} {y : Wave.Triple s}

open Pulse Pulse.BusRun

def begun (p : Plan) (s : Level) (j : Fin 3) := stageAt s p j.val + afterRead (bench p s)

theorem closes (setup : p.setup = 305) (j : Fin 3) :
    begun p s j + Pulse.fee s.next = stageAt s p (j.val+1) := by
  rw [stageStep,begun,Nat.add_assoc,ReadBack.priced,length s.next setup];rfl

theorem bounds (c : Funded v (task y)) (j : Fin 3) :
    let w := bench p s
    s.next.process + Proc.loadedAt w < begun p s j ∧
      begun p s j < s.next.process + Proc.cut w ∧
      s.next.process + Proc.cut w < s.next.growing := by
  intro w
  have u := Proc.times w
  have f : s.next.process + w.total ≤ s.next.growing := w.inTime c.ready
  have l : Proc.loadedAt w < w.refreshCost+afterRead w := by
    have q := Proc.codePos w
    have eq : afterRead w = Proc.storeAt w := by
      unfold afterRead beforeRead afterPost beforePost startArgs posting ReadBack.fetching Proc.storeAt;omega
    unfold Proc.loadedAt Proc.stamp
    rw [Nat.mul_zero,eq]
    omega
  have e : begun p s j = s.next.process+w.refreshCost+j.val*w.passCost+afterRead w := rfl
  have z := Nat.mul_le_mul_right w.passCost (show j.val ≤ 2 by omega)
  have w₀ := ReadBack.priced w
  have pos := Proc.codePos w
  rw [e]
  unfold Proc.cut at *
  omega

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (setup : p.setup = 305)
include h reads md setup
variable (cap : Slot.boxes ≤ mailCount s) (ok : Height.Scale s.plan r)
    (codec : p.codec = Syntax.program)
include cap ok codec

theorem atLoad (l : Fin 3) (j : Draw.Strip s) :
    registers v d x (date s.next j.val (begun p s l)) j.val (Live.low resultSlot) =
      Proc.drawn p d x j := by
  have a := Proc.room reads.cost j
  have w := windowDates reads.cost (p:=p) j.val
  have z := Proc.sizes (visitAt p s j.val)
  have he : Proc.word v d x j.val (entry s.next j.val) 110 = Proc.drawn p d x j :=
    sample h reads codec md setup cap ok j
  have off : (visitAt p s j.val).addr.toNat ≠
      Frontier.Binary.width s.next.next + utility s.next.next → Proc.drawn p d x j = false :=
    fun ne => ite_eq_right (fun eq => ne ((Int.toNat_natCast _).trans eq))
  have bgn : begun p s l = Protection.begin (visitAt p s j.val) +
      l.val*(visitAt p s j.val).passCost + Protection.afterRead (visitAt p s j.val) := rfl
  have three := Nat.mul_le_mul_right (visitAt p s j.val).passCost (show l.val ≤ 2 by omega)
  have st := fed h reads md ok codec a he off (t:=date s.next j.val (begun p s l))
    (by unfold date;omega) (by unfold date;omega)
  rw [date_count] at st
  exact st.loaded (by omega)

theorem sourceBit (l : Fin 3) (i : ℕ) :
    BusRun.old v d x (begun p s l) resultSlot (Fin.last (Seed.width s)) i =
      Upper.readBit (Proc.drawn p d x) i := by
  rw [BusRun.old,Pulse.atAge,scalar_bit,BusRun.channel,Fin.lastCases_last,inputBit,Upper.readBit]
  by_cases e : i ≤ Desk.stem Access.fixed s.next
  · rw [ite_eq_left e]
    erw [dite_eq_left (Nat.lt_succ_of_le e)]
    exact atLoad h reads md setup cap ok codec l ⟨i,Nat.lt_succ_of_le e⟩
  rw [ite_eq_right e]
  erw [dite_eq_right (show ¬i < Desk.stem Access.fixed s.next+1 from fun h => e (Nat.le_of_lt_succ h))]


end
end Gacs.Paper.Uniform.Live.Parity.Scalar
