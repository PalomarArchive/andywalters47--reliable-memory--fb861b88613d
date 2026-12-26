module

public import Gacs.Paper.Uniform.LiveScalarTerm

/-! §19.5. During preparation the warm gate reads Cpt to its right. The terminal’s trailer is padded with zero. All three arithmetic windows finish before the final old-state vote. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Scalar
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n k j r : ℕ} {y : Wave.Triple s}

open Pulse Pulse.BusRun

theorem rightPin (cl : Turn.rowAt d.paint (Turn.Powered.controls (d.line v t)) t) :
    BusRun.pin v d x t j (some true,Ribbon.cpt) = outputSource v d x j t := by
  rw [BusRun.pin,lines,feed,ite_eq_right (by decide),ite_eq_left (by decide)]
  exact (litSide cl x j).2

def halt (s : Level) (l : Fin 3) := moment s l + Pulse.fee s

def deterministic (v : Literal p m) (y : Wave.Triple s) :=
  Desk.narrow (s:=s.next) (a:=slots Access.fixed s.next)
    (false,Table.output (machine v) (task y))

theorem padding (j : Draw.Strip s) (e : ¬j.val < Desk.stem Access.fixed s.next) :
    deterministic v y j = false := by
  have w : j = Fin.natAdd (Desk.stem Access.fixed s.next) (0 : Fin 1) := by
    apply Fin.ext
    have h : j.val < Desk.stem Access.fixed s.next + 1 := j.isLt
    rw [Fin.val_natAdd];simp;omega
  rw [w]
  unfold deterministic Desk.narrow
  dsimp only
  erw [Fin.append_right]

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (setup : p.setup = 305)
include h reads md setup
variable (cap : Slot.boxes ≤ mailCount s) (ok : Height.Scale s.plan r)
    (codec : p.codec = Syntax.program)
include cap ok codec
theorem resultEnd (l : Fin 3) (good : Desk.Wave.Inputs (d.trace v y root) l) (j : Draw.Strip s) :
    registers v d x (date s.next j.val (halt s.next l)) j.val (Live.low (Slot.vote l.val)) =
      deterministic v y j := by
  have req := answerCalls h reads md setup l
  have b : j.val < s.next.Q := Int.ofNat_lt.mp (Proc.room reads.cost j).2
  have dst : Slot.vote l.val < 30 ∨ Slot.vote l.val = drawSlot :=
    .inl (by unfold Slot.vote;omega)
  have tag : scalarKind .result := .inr (.inl rfl)
  rw [halt,output reads.cost cap ok codec dst tag req b]
  let t := date s.next j.val (Pulse.endAge s.next (moment s.next l))-1
  have P := (stages s.next).1
  have e : t+1 = date s.next j.val (Pulse.endAge s.next (moment s.next l)) := by
    unfold t date Pulse.endAge;omega
  have lo : moment s.next l ≤ Wave.count s.next j.val t := by
    unfold Wave.count t date Pulse.endAge;omega
  have hi : Wave.count s.next j.val t < Pulse.endAge s.next (moment s.next l) := by
    unfold Wave.count t date Pulse.endAge;omega
  have bound : Wave.count s.next j.val t < moment s.next l + Draw.length p s.next := by
    unfold Pulse.endAge at hi;rw [← length s.next setup];simp only [Pulse.fee,Visit.code];omega
  have clk := (req _ b t lo (by rw [length s.next setup];exact bound)).1
  rw [← e,initial reads.cost codec dst tag req b
    (show Pulse.own Header.prepared by unfold Pulse.own Header.prepared;omega) lo hi]
  have hit : Systematic.marked p s.next j.val t l := ⟨_,window j.val l (Draw.funded reads.cost)
    lo bound,rfl⟩
  simp only [Syntax.prepareNarrow,Syntax.preparedBit,Syntax.stop,BusRun.head,
    Scope.number,Int.toNat_natCast,show (5:ℕ) ≠ 6 by decide,show (5:ℕ) ≠ 0 by decide,
    ite_false,written]
  change actBit (BusRun.pin v d x t j.val) (registers v d x t j.val Header.prepared)
    (if j.val < Desk.stem Access.fixed s.next then Act.copy (some true,Ribbon.cpt) else Act.fill false) = _
  by_cases b₀ : j.val < Desk.stem Access.fixed s.next
  · rw [ite_eq_left b₀]
    have k : j.val < (task y).q := by
      have a := narrow_room (task y)
      change j.val < (task y).trailer at b₀;omega
    change BusRun.pin v d x t j.val (some true,Ribbon.cpt) = _
    rw [rightPin clk]
    exact (judged reads.cost good ⟨j.val,k⟩
      ((time s.next l (Draw.funded reads.cost)).1.trans lo) hit).trans
      (congrFun (Desk.information _ _ reads.clean) j)
  rw [ite_eq_right b₀]
  exact (padding _ b₀).symm


end
end Gacs.Paper.Uniform.Live.Parity.Scalar

