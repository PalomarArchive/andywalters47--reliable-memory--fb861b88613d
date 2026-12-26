module

public import Gacs.Paper.Gap15.ClockRecoveryCone

/-! G · §17.2 → §20.2. A strike on or before the retained capture cannot explain the subsequent split by an old decision. A single protected pitch bounds the age of the entire restored row at re-entry. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m : ℕ} {i j : Event}


namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)


variable {w r₀ : Time} {i : ℕ}


open Gap15 Fifteen



open Ballot
namespace Restart
variable {e : j.Pending} (q : e.Restart w b a t k)
include q

theorem not_ready (f : funded j.s) (room : 400000000 ≤ j.s.plan.R)
    (fresh : e.freshRow w) (cost : 3*j.s.high ≤ w)
    (band : j.protectedBand e.y e.a (leadIn j.s w) e.v)
    (first : b = w) (on : i < j.s.Q) : ¬Ballot.reached j e.y a i := by
  subst b
  obtain ⟨m,core,clean⟩ := e.refuge band room
  have end' : a ≤ w+62000000*j.s.high :=
    q.short.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) zero_le))
  have start : seedAt j.s w ≤ w := le_self_add.trans (seed_date cost).le
  have mi := Nat.lt_of_succ_lt core.inner.2
  have row := fresh w ⟨start,le_rfl⟩
  have low := core.young row.1 row.2
  have clear : j.cleanStrip e.y m 1000000000 (seedAt j.s w) a :=
    clean.sub le_rfl le_rfl ((q.order cost).2.trans q.high.1)
  have safe := j.reserve_column f core.space (seed_date cost).le
    (fun z h => ⟨(fresh z h).1,fun k related => e.freshWide room fresh h
      (Nat.lt_of_succ_lt (around.inner core.space related).2)⟩)
    clear q.back (end'.trans (add_le_add le_rfl (cone_price j.s)))
  have self : around m 0 m := ⟨le_rfl,le_rfl⟩
  have part (z) (h : z ∈ Set.Icc w a) : z ∈ Set.Icc (seedAt j.s w) a :=
    ⟨start.trans h.1,h.2⟩
  have run : MemberRun j.A (Nineteen.place j.s e.y m) w a :=
    ⟨j.ground,q.back,fun z h => (safe z (part _ h)).1.life _ self,
      fun z h => clear m (self.weaken (by decide)) z (part _ h)⟩
  have drift := j.body_drift (n:=61000000) run (by rw [Nat.cast_ofNat]; exact q.short)
    (fun z h => (safe z (part _ h)).2 m self)
  change (stateRow j.r j.h e.y a m).age.val ≤ (stateRow j.r j.h e.y w m).age.val
    + 2*61000000+2 at drift
  have row' := (e.body f q.high.2.1).rows a ⟨le_rfl,(q.order cost).2⟩
  have len := pitch_distance (n:=j.s.Q) row'.2.1 mi i on (by omega) (by omega)
  have sz := core.size
  have pay := (Ballot.margin j.s room).1
  change ¬ j.s.process ≤ (stateRow j.r j.h e.y a i).age.val+1
  omega

end Restart

end Stage.Pending

end
end Gacs.Paper.Frontier
