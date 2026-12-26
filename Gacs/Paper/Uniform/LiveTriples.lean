module

public import Gacs.Paper.Uniform.LiveSurvey
public import Gacs.Paper.Uniform.LiveMailWords
public import Gacs.Paper.Uniform.LiveCmdProcess

/-! §§18–19. The real tiled line now supplies every read from the
initial upper row. The result latch and each command are about
the same program and the actual adjoining old symbols. -/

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


theorem travel (mail : EmptyMail v d) : Travel v d := by
  intro k h j a
  have z := mail.words h a
  refine ⟨z.1,?_⟩
  intro b
  cases b
  · exact z.2.1
  · exact z.2.2

variable (v : Literal p m) (u : UpperRow s) (paint : Bool)
    (coins : ℕ → ℤ → Bool) (wide : Extra s)

/-- Clean control and command observations. This does not yet say
that the successor utility tape is the encoded successor. -/
structure Operates : Prop where
  members : ∀ t, t < 132*(s.next.U+s.next.process) →
    ∀ x, Turn.seat s.next x = 0 →
    Thirteen.full (fun k => ((seed u paint coins wide).line v t (x+(k:ℕ))).2.1.core.val)
  result : ∀ x, Turn.seat s.next x = 0 → ∀ i, Wave.inside s.next i →
    ((seed u paint coins wide).line v (entry s.next i) (x+i)).2.1.result =
      Eval.marked (Table.output (machine v) (task (triple u x))).1
  command : ∀ x, Turn.seat s.next x = 0 → ∀ i, Wave.inside s.next i →
    ∀ t, entry s.next i ≤ t → t < date s.next i s.next.growing →
    Access.job p ((seed u paint coins wide).site v x t i).blur =
      workJob v (triple u x) i (Wave.count s.next i t - s.next.process)

theorem allRead (codec : p.codec = wires) (mode : p.mode = .guarded)
    (fund : ∀ y : Wave.Triple s, Funded v (task y)) (ok : honest u paint) :
    ∀ k (root : Turn.seat s.next k = 0),
       TwoReads v (seed u paint coins wide) root (triple u k) :=
  fun _ h => survey codec mode fund ok (travel (cleared v u paint coins wide mode (fund _))) h

theorem operates (codec : p.codec = wires) (mode : p.mode = .guarded)
    (fund : ∀ y : Wave.Triple s, Funded v (task y)) (ok : honest u paint) :
    Operates v u paint coins wide := by
  have reads := allRead v u paint coins wide codec mode fund ok
  have h : Colonies v (seed u paint coins wide) := fun k b => ⟨triple u k,reads k b⟩
  exact ⟨h.strip,fun k b _ a => h.decision (reads k b) a,
    fun k b _ a _ l r => h.job (reads k b) a l r⟩


end
end Gacs.Paper.Uniform.Live.Systematic
