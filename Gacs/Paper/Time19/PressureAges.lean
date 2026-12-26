module

public import Gacs.Paper.Time19.PressureRate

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

variable {p : Design} {δ : ℝ} {j : Stage p δ} {x c y : ℤ} {a b t u v q : Time}
  {r : Bool} {i : Address j.s}

theorem ringStep (h : ringAge j c q) (delay : q+j.s.low/4 ≤ t) (time : below j.s q)
    (on : j.present (body j c i.val) q)
    (step : Follows (atCol j c i.val q) (col j c i.val t))
    (live : (col j c i.val t).kind.live)
    (addr : (col j c i.val t).core.val.addr = i) :
    ((col j c i.val t).core.val.age.val:Time)*j.s.low ≤ 4*t := by
  rcases sourceOf step ((p.present _ _).mp on) live with
    ⟨fresh,_⟩|⟨fresh,_⟩|⟨alive,same,age,_⟩|⟨r,see,alive,pos,copy,_⟩
  · rw [fresh,Nat.cast_zero,zero_mul]; exact zero_le
  · rw [fresh,Nat.cast_zero,zero_mul]; exact zero_le
  · have stay : (col j c i.val q).core.val.addr = i := same.symm.trans addr
    have early := (h i stay).early time alive
    apply rate (h i stay alive) delay
    rw [age]
    apply ageSmall (i:=atCol j c i.val q) early
    intro u sight good
    have related : ((atCol j c i.val q).side u).2.core.val.addr.val = i.val + sign u := by
      have pos : ((atCol j c i.val q).side u).2.core.val.addr.val =
        (col j c i.val q).core.val.addr.val + sign u := good.next
      rw [stay] at pos; exact pos
    have active : ((atCol j c i.val q).side u).2.kind.live := by
      rw [show ((atCol j c i.val q).side u).2.kind = .member from good.that.1]
      decide
    exact (h.compass sight related).early time active
  rw [addr] at pos
  exact rate (h.compass see pos alive) delay
    ((congrArg Fin.val copy).le.trans (Nat.le_succ _))

theorem guardAges : GuardAges := by
  intro p δ j x c i t start loc space
  suffices ∀ n : ℕ, ∀ v : Time, ⌊v⌋₊ = n →
      v ≤ byFinish p.plan j.n + 3*j.s.high → below j.s v → ringAge j c v
      from fun endAt time => this _ t rfl endAt time i
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v date paid early z addr live
    obtain ⟨q,older,delay,on,act⟩ := priorLive start loc space paid live
    have oldDay := early.back (le_self_add.trans delay)
    have prev := ih _ (older.trans_eq date) q rfl ((le_self_add.trans delay).trans paid) oldDay
    exact ringStep prev delay oldDay on act live addr
end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
