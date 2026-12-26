module

public import Gacs.Paper.Time19.PressureSeverGoal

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
variable {y : ℤ} {r : Bool} {q t : Time} {k : ℕ}
variable {a : ℤ} {n : ℕ}

theorem coreGuard.belt (space : coreGuard (installed g).plan e.j.n e.x y) : between e.j e.x y := by
  let h := (e.j.data y 0).core.val.addr
  simpa only [own] using coreBelt e.j space h h

theorem coreGuard.home (space : coreGuard (installed g).plan e.j.n e.x y) :
    inner (installed g).plan e.j.n e.x y := by
  let i := (e.j.data y 0).core.val.addr
  simpa only [own] using (space.belt.housed i) i

theorem deathAt (seed : Seeded) (space : coreGuard (installed g).plan e.j.n e.x y)
    {s : ℕ} (from₀ : s ≤ n) (cap : ((n+1:ℕ):Time) ≤ t) (limit : t ≤ e.stop) (old : markedAt e y a n)
    (gone : ¬markedAt e y a (↑(n+1:ℕ))) : Expelled e y a s t := by
  have diff : e.j.h y (↑(n+1:ℕ)) ≠ e.j.h y n := by
    intro h
    apply gone
    unfold markedAt Stage.data
    rw [h];exact old
  have last := cap.trans limit
  have on : e.j.present y n := ((installed g).present _ _).mpr
    (old.1.trans_ne (by decide : Kind.germ ≠ .vac))
  obtain ⟨u,lo,_,calm,eq,step⟩ := beforeSwitch' e.waiting.1 space.home
    ((last.trans e.time).trans le_self_add) (switchAt (j:=e.j) diff) on
  have was : markedAt e y a u := by
    unfold markedAt Stage.data
    rw [eq];exact old
  refine ⟨n,u,from₀,lo,cap,calm,eq,was,step,?_,gone⟩
  by_contra timer
  have early := lo.le.trans last
  have low : below e.j.s e.stop := earlyStop g e (seed g e.j) (room1024 e)
  have young := localAge (seed g e.j) e.waiting.1 ((early.trans e.time).trans le_self_add)
    (low.back early) space.belt (by rw [was.1];decide)
  have no : ¬ending (sight e.j y u) := by
    intro cut
    have atEnd : (e.j.data y u).core.val.age.val = e.j.s.U-1 := cut.1
    have := stages e.j.s
    omega
  have live := carry step was.1 timer no
  exact gone ⟨live,(congrArg Subtype.val (captured step was.1 live).1).trans was.2⟩

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
