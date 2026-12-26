module

public import Gacs.Paper.Time19.PressureBoundRead

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {g : Goal} {e : Round g}
variable {c : ℤ} {i k : Address e.j.s} {b q t u : Time} {r : Bool}
variable {j : Address e.j.s}

theorem followsCount.bound (d : followsCount e c k u i b) (seed : Seeded) (ok : Ordered e c b)
    (old : stands e c j u) (r : Bool) : further r (limitAt e c j b r) (limitAt e c k u r) := by
  have endpoints := recordedAll_proof seed g e c u (ok.before d.2.1) k d.1
  suffices ∀ n : ℕ, ∀ t : Time, ⌊t⌋₊ = n → t ≤ b → ∀ j, stands e c j t → stands e c j u →
      further r (limitAt e c j t r) (limitAt e c k u r) from
    this _ b rfl le_rfl j (ok.clear.stay seed ok.cap old d.2.1 le_rfl) old
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t date hi z live prior
    obtain ⟨q,older,qt,_,present,act,hist⟩ := historyStep seed (ok.before hi) live
    have early := qt.le.trans hi
    have prev := ih _ (older.trans_eq date) q rfl early
    have localCase (eq : limitAt e c z t r = z.val) : further r (limitAt e c z t r)
        (limitAt e c k u r) := by rw [eq];exact endpoints k d.1.read.1 r z prior
    rcases previousKind act present live.on with before|lat
    · have was : stands e c z q := hist.stood live ⟨before,
        (congrArg Subtype.val (captured act before live.on).1).symm.trans live.addr⟩
      rcases boundRead was live act hist r with own|same|⟨m,pos,st,eq⟩
      · exact localCase own
      · rw [same];exact prev z was prior
      have known : stands e c m u := by
        rcases le_total q u with low|late
        · exact ok.clear.stay seed ok.cap st low d.2.1
        by_contra fresh
        exact (d.noNew seed ok late early prior st fresh pos)
      rw [←eq]
      exact prev m st known
    rcases bornEnd lat live act hist r with own|⟨m,_,st,eq,_⟩
    · exact localCase own
    have late : q ≤ u := by
      by_contra low
      have was := ok.clear.stay seed ok.cap prior (not_le.mp low).le early
      exact Kind.noConfusion (was.on.symm.trans lat)
    rw [←eq]
    exact prev m st (ok.clear.stay seed ok.cap st late d.2.1)

theorem notOvertaken : NotOvertaken := by
  intro seed g e c b ok k u i d j old r
  have center := d.1.read.1
  have later := ok.clear.stay seed ok.cap old d.2.1 le_rfl
  have eq := (recordedAll_proof seed g e c u (ok.before d.2.1) k d.1).eq seed
    (ok.before d.2.1) old center r
  have hi := (endpointTrace seed g e c b ok.cap ok.clear b le_rfl j later r).2 u d.2.1 old
  rw [eq] at hi
  exact (d.bound seed ok old r).same hi

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
