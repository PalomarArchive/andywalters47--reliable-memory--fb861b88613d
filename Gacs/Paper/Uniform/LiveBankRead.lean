module

public import Gacs.Paper.Uniform.LiveVoteMoment
public import Gacs.Paper.Uniform.LiveResult

/-! §§19.5–7. On every funded systematic result pass each paid
physical vote bit agrees with the literal tape answer by the
local read before Process. Repeat writes have the same value. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access
open scoped Classical
noncomputable section

open Seventeen Desk Desk.Wave
open scoped Template.Eval

open Frontier
variable {s : Level} {p : Plan} {m : ℕ} {v : Literal p m} {d : Seed s}
    {x i : ℤ} {y : Wave.Triple s} {t : ℕ}

variable {root : Turn.seat s.next x = 0} {r : Fin 3}


variable (h : Colonies v d) (codec : p.codec = wires)
  (fund : Funded v (task y)) (ok : Inputs (d.trace v y root) r)
  (j : Fin (task y).q)

include fund ok in
theorem judged (lo : s.next.compute ≤ Wave.count s.next j.val t)
    (hit : marked p s.next j.val t r) :
    outputSource v d x j.val t = Desk.answer (machine v) (task y) j := by
  have a : Wave.inside s.next j.val := ⟨by omega,Int.ofNat_lt.mpr (j.isLt.trans fund.narrow)⟩
  obtain ⟨k,g⟩ := onPaid fund a lo hit
  have e := congrFun ((d.trace v y root).output r fund ok t k g.le) j
  change (current (d.site v x t (1+(j.val:ℤ))).blur).bit = _ at e
  rw [add_comm] at e
  exact e

include h codec fund ok in
theorem byVote (after : writesAt s.next j.val r < t) (prior : t ≤ entry s.next j.val) :
    bankAt v d x j.val t r = Desk.answer (machine v) (task y) j := by
  have a : Wave.inside s.next j.val := ⟨by omega,Int.ofNat_lt.mpr (j.isLt.trans fund.narrow)⟩
  obtain ⟨hit,lo,_⟩ := atFirst fund j.val r
  have room := Wave.arrival s.next a
  induction t with
  | zero => omega
  | succ t ih =>
    have since : writesAt s.next j.val r ≤ t := by omega
    have low : s.next.compute ≤ Wave.count s.next j.val t := by
      unfold Wave.count at lo ⊢;omega
    have high : Wave.count s.next j.val t < s.next.process := by
      rw [entry_date] at prior
      have q := stages s.next
      unfold Wave.count;unfold date at prior;omega
    have c := (h.sound t (by omega) (Wave.warm low)).clock
    rw [voteOn codec fund c root a low high]
    split
    · exact judged fund ok j low (by assumption)
    rename_i miss
    have lt : writesAt s.next j.val r < t := since.lt_of_ne fun eq => miss (eq ▸ hit)
    exact ih lt (by omega)


end
end Gacs.Paper.Uniform.Live.Systematic
