module

public import Gacs.Paper.Frontier.ReceiptDateBlank

/-! §18.1. Trace old leading markers on the receiver, up to but excluding the terminal register. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen ClearLine
open Live.Mail Live.Mail.Drain
namespace Freshness
variable {s : Level} {S D : Type} {A : Scene s S D} {lo hi u v t : Time}
  {axis : ℤ → ℤ} {takeAt : ℤ → S → Option Token}
  {p : Token} {q i : ℤ} {clock : ℤ → Time → ℕ}
local notation "L" => lane A axis takeAt
local notation "H" => A.M.P.upper

/-- There is no later address to stop the leading packet while it is mobile. -/
theorem flowMax {x : Lane} {y : Option Token} (gate : Flow q i x y)
    (valid : ∀ r, y = some r → r.home < q)
    (old : x (i-1) = some p) (label : p.home = q-1)
    (below : i < 2*q) : y = some p := by
  obtain ⟨z,h,e|later⟩ := gate.passing old (by omega)
  · exact e ▸ h
  have := valid z h
  omega

variable (run : Service A axis takeAt lo hi q)
include run

theorem supplied (on : 0 ≤ i ∧ q ≤ i ∧ i < 2*q) (low : lo ≤ u)
    (last : t ≤ hi) (call : PhysicalRead A (axis i) u t)
    (absent : L u i ≠ some p) (seen : L t i = some p) :
    L u (i-1) = some p := by
  rcases (run.step _ on.1 on.2.2 _ _ low last call).ordinary (by omega) with turn|post
  · exact (turn.source p seen).resolve_right (fun h => absent h.1)
  exact False.elim (post.2.1.not_ge on.2.1)

set_option maxHeartbeats 440000 in
/-- Five old dwells cover all delayed observations. If the leading marker
is still held, its next site must have sampled before that copy arrived. -/
theorem mobileMax (on : q ≤ i ∧ i < 2*q-1) (last : t ≤ hi)
    (late : lo+5*H ≤ t) (label : p.home = q-1) (present : L t i = some p) :
    ∃ u, lo ≤ u ∧ u < t ∧ t < u+5*H ∧ L u (i-1) = some p := by
  have sum (w : Time) : w+5*H = w+H+2*H+2*H := by ring
  have bound : lo+H+2*H+2*H ≤ t := (sum lo).symm.le.trans late
  have first : lo+2*H ≤ t :=
    (add_le_add_left (le_self_add.trans le_self_add : lo ≤ lo+H+2*H) (2*H)).trans bound
  have rng : 0 ≤ i ∧ i < 2*q := by omega
  obtain ⟨u,l,ut,date,old⟩ := serviceAt run rng first last
  rcases old.ordinary (by omega) with gate|post
  · rcases gate.source p present with prev|⟨held,⟨_,above⟩|⟨endAt,_⟩⟩
    · refine ⟨u,l,ut,?_,prev⟩
      rw [sum]
      exact date.trans_le (add_le_add_left (le_self_add.trans le_self_add) _)
    · have paid := (lt_of_add_lt_add_right (bound.trans_lt date)).le
      obtain ⟨v,_,vu,cost,prior⟩ := serviceAt run (i:=i+1) (by omega)
        ((add_le_add_left le_self_add _).trans paid) (ut.le.trans last)
      have early := (lt_of_add_lt_add_right (paid.trans_lt cost)).le
      have gone : L v i ≠ some p := by
        intro atV
        apply above
        apply flowMax prior _ _ label (by omega)
        · exact fun _ h => (run.legal _ ⟨l,ut.le.trans last⟩ h).stop
        simpa using atV
      obtain ⟨d,r,_,ru,recent,call,off,tag⟩ :=
        arose (run.run _ rng.1 rng.2) (ack:=fun z => takeAt i z = some p)
          (le_self_add.trans early) gone vu.le (ut.le.trans last) held
      have floor := (lt_of_add_lt_add_right (early.trans_lt recent)).le
      refine ⟨d,floor,call.before.trans_le (ru.trans ut.le),?_,
        supplied run (by omega) floor (ru.trans (ut.le.trans last)) call off tag⟩
      rw [sum]
      exact date.trans (add_lt_add_left (cost.trans (add_lt_add_left recent _)) _)
    omega
  exact False.elim (post.2.1.not_ge on.1)

end Freshness

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime


