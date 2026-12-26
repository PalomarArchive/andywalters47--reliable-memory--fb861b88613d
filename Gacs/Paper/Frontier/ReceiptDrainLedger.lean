module

public import Gacs.Paper.Frontier.ReceiptDrainShape
public import Gacs.Paper.Frontier.ReceiptDrainOrder

/-! §18.1. Decode old occupied slots without guessing a tag or post date. State precisely the well-formedness required of a prior packet. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
  {δ : ℝ} (j : Stage a.design δ) {x y : ℤ} {w u v t lo hi : Time} {k l : Bool} {f : Live.Field}

open Live.Mail Live.Mail.Drain
namespace ClearLine
variable {fromRow intoRow : ℕ → ℤ} {i : ℤ} {n : ℕ}

local notation "Cells" => physical j.s fromRow intoRow
local notation "J" => journal a j fromRow intoRow k f
local notation "X" => sight a j

def compact (s : Level) (k : Bool) (i : ℤ) (v : Live.Letter) :=
  ∀ z, v = some z →
    ∃ p, Scope s.Q i p ∧ Drain.packet s k (land s i) p = z

def intact (fromRow intoRow : ℕ → ℤ) (k : Bool) (f : Live.Field) (t : Time) :=
  ∀ i, within j.s i → compact j.s k i
    (box a j (j.h (physical j.s fromRow intoRow i) t) k (land j.s i) f)

theorem decode_packet {s : Level} {p : Token} (e : Live.Mail.within s p.home) :
    decode s k (Drain.packet s k l p) = p := by
  have eq := Live.Mail.target k l (fun _ => (p.time,p.bit)) e
  have d : Live.Mail.place s k (Drain.packet s k l p).target = p.home := by
    rw [Drain.packet,eq]
    cases k <;> simp [Live.Mail.place]
  exact (show (⟨Live.Mail.place s k (Drain.packet s k l p).target,p.time,p.bit⟩ : Token) = p
    by rw [d])

variable (ok : intact a j fromRow intoRow k f t)
include ok

theorem scopedNow : scopedRow j.s.Q (J t) := by
  intro i p seen
  by_cases good : within j.s i
  · have h := seen
    unfold journal lane probe at h
    rw [ite_eq_left good] at h
    obtain ⟨z,old,d⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨m,legal,stamp⟩ := ok i good z old
    rw [←stamp,decode_packet (s:=j.s) ⟨legal.start,legal.stop⟩] at d
    exact d ▸ legal
  rw [off a j good] at seen
  contradiction

theorem oldBank (on : n < j.s.Q) :
    box a j (j.h (pathAt fromRow intoRow l n) t) k l f =
      showAt j.s k l (J t (Drain.offset j.s l n)) := by
  have h := ok _ (onLane a j on l)
  rw [half a j on l,atPitch a j on l] at h
  rw [raw a j on]
  cases eq : box a j (j.h (pathAt fromRow intoRow l n) t) k l f with
  | none => rfl
  | some q =>
    obtain ⟨m,valid,match'⟩ := h _ eq
    rw [half a j on l] at match'
    rw [Option.map_some,←match',decode_packet (s:=j.s) ⟨valid.start,valid.stop⟩];rfl
end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

