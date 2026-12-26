module

public import Gacs.Paper.Uniform.LiveScalarWindow

/-! §19.5, §19.7. Specialize the age argument to each of the three actual result repetitions and the separate random pass. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Scalar
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z r : ℕ} {y : Wave.Triple s}

open Pulse Pulse.BusRun

def moment (s : Level) (l : Fin 3) := Wave.due s l 0

theorem length (s : Level) (setup : p.setup = 305) : Pulse.fee s = Draw.length p s := by
  rw [Draw.length,setup];rfl

theorem time (s : Level) (l : Fin 3) (u : Draw.Budget p s) :
    s.compute ≤ moment s l ∧ moment s l + Draw.length p s + 2*s.Q ≤ s.process := by
  have a := (Wave.room s l).1
  have b : 4*Eval.unit s ≤ Eval.span s := by unfold Eval.unit;omega
  unfold Draw.Budget at u
  unfold moment Wave.due
  exact ⟨by unfold Wave.origin;omega, by omega⟩

theorem window {s : Level} (i : ℕ) (l : Fin 3) (u : Draw.Budget p s)
    (lo : moment s l ≤ Wave.count s i t)
    (hi : Wave.count s i t < moment s l + Draw.length p s) :
    ((⟨s,i,p.setup⟩ : Visit).compute (clock s (Wave.count s i t))).pending =
      some (BusRun.head s .result .cpt (Slot.vote l.val) i
        (Wave.count s i t-moment s l)) := by
  let k := Wave.count s i t-moment s l
  have bound := (time s l u).2
  have e : Wave.count s i t = Wave.due s l k := by
    unfold k; unfold moment Wave.due at lo ⊢;omega
  have v : 2+k+s.Q ≤ Eval.unit s := by unfold k; unfold Draw.Budget at u;omega
  have g : k < (p.setup+42)*s.Q := by change k < Draw.length p s;unfold k;omega
  let face : Face := ⟨i,Wave.count s i t,true,true,false,false,false⟩
  have w := Wave.issued s l k i 0 p.setup 0 face rfl e v g
  have lt : face.age < s.process := by change Wave.count s i t < _;omega
  rw [Visit.issue,ite_eq_right (fun a => lt.not_ge a.1),
    ite_eq_left (show face.member = true by rfl)] at w
  exact w

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (setup : p.setup = 305)
include h reads md setup
theorem answerCalls (l : Fin 3) :
    callsAt v d x (moment s.next l) (BusRun.head s.next .result .cpt (Slot.vote l.val)) := by
  have e := Draw.funded reads.cost
  have a := time s.next l e
  apply schedule h md root _ _ a.1 (by rw [length s.next setup];exact a.2)
  intro i t lo hi
  rw [length s.next setup] at hi
  have w := window i l e lo hi
  exact w

theorem randomCalls :
    callsAt v d x (Draw.beginAge p s.next) (BusRun.head s.next .random .rand drawSlot) := by
  have e := Draw.funded reads.cost
  apply schedule h md root
  · unfold Draw.beginAge Draw.pulse Wave.origin;omega
  · rw [length s.next setup]
    exact (Draw.tailRoom e).trans (Wave.room _ 2).1
  intro i t lo hi
  rw [length s.next setup] at hi
  have w := Draw.remaining e lo
  dsimp only at w
  rw [ite_eq_left (show Wave.count s.next i t < Draw.endAge p s.next from hi)] at w
  exact w


end
end Gacs.Paper.Uniform.Live.Parity.Scalar

