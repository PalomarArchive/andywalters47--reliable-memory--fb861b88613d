module

public import Gacs.Paper.Uniform.LiveMailCatch
public import Gacs.Paper.Uniform.LiveCmdRow
public import Gacs.Paper.Uniform.LiveSelect

/-! §18.3 → 19.4. Actual old views on both sides of a
colony edge. Through the initial phase the clock theorem
does not require any local decision to succeed. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Nine Twelve Thirteen Seventeen Template Frontier Access
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t : ℕ}


def peer (s : Level) (x : ℤ) (k : Bool) := x + (s.Q:ℤ)*dir k

theorem peer_root {s : Level} {x : ℤ} (r : Turn.seat s x = 0) (k : Bool) :
    Turn.seat s (peer s x k) = 0 := by
  unfold Turn.seat peer
  rw [Int.add_mul_emod_self_left]
  exact r

theorem reverse_peer (s : Level) (x : ℤ) (k : Bool) : peer s (peer s x k) (!k) = x := by
  cases k <;> simp [peer,dir]

def Seed.port (v : Literal p m) (d : Seed s) (x : ℤ) (t : ℕ) (i : ℤ) :=
  Access.pre (d.site v x t i).blur

namespace Seed
variable (a : t ≤ 132*s.next.process)
include a

private theorem visible (x i : ℤ) (j : Bool) :
    ((d.site v x t i).old.side j).2.kind.live := by
  have h : ((d.site v x t i).old.side j).2.kind = .member :=
    (d.initialClock v a _).here
  rw [h]; decide

theorem portSide (x i : ℤ) (j : Bool) :
    (d.port v x t i).side j = (d.port v x t (i+sign j)).center := by
  let u := (d.site v x t i).blur
  let r := d.site v x t (i+sign j)
  have raw : ((Control.masked (ports (Access.input u) Cell.raw)).side j).2 =
      r.data.center.2.1 := by
    rw [Access.old]
    change (u.seen.side j).2 = _
    rw [Access.seen,Sample.seen,Control.masked]
    simp only [ite_eq_left (visible (d := d) (v := v) a x i j)]
    change (d.line v t (x+i+sign j)).2.1 = (d.line v t (x+(i+sign j))).2.1
    rw [add_assoc]
  have e : (Access.side j u).old = (current r).old :=
    neighbor (d.initialClock v a) x i j
  change Card.mk (face ((Control.masked (ports (Access.input u) Cell.raw)).side j).2
      (Access.side j u).old.fresh) (Access.side j u).old.rack = _
  rw [e,raw]
  rfl

theorem adjacent (x i : ℤ) (j : Bool) : (d.port v x t i).adjacent j = true := by
  let u := (d.site v x t i).blur
  change (Control.masked (ports (Access.input u) Cell.raw)).adjacent j = true
  rw [Access.old]
  change u.seen.adjacent j = _
  rw [Access.seen,Sample.seen,Control.masked]
  have active : (d.site v x t i).old.center.2.kind ≠ .vac := by
    change (d.site v x t i).data.center.2.1.kind ≠ .vac
    rw [member (d.initialClock v a)]
    decide
  simp only [ite_eq_left (And.intro active (visible (d := d) (v := v) a x i j))]
  rfl

theorem front (r : Turn.seat s.next x = 0) (b : inside s.next i) :
    let h := (d.port v x t i).center.here
    h.addr = i ∧ h.age = count s.next i (d.base+t) % s.next.U ∧
      h.live = true ∧ h.member = true ∧ h.germ = false ∧ h.doomed = false := by
  have e := d.initialClock v a
  have f := Seed.located e r b
  refine ⟨f.1,f.2,?_,?_,?_,(e _).live⟩
  · change decide ((d.site v x t i).data.center.2.1.kind.live) = true
    rw [member e]; decide
  · change decide ((d.site v x t i).data.center.2.1.kind = .member) = true
    rw [member e]; decide
  change decide ((d.site v x t i).data.center.2.1.kind = .germ) = false
  rw [member e]; decide

theorem frontAge (r : Turn.seat s.next x = 0) (b : inside s.next i)
    (ready : d.base = 0 ∨ 65*s.next.Q ≤ t) :
    (d.port v x t i).center.here.age = count s.next i t := by
  have f := (front (d:=d) (v:=v) a r b).2.1
  have g := stages s.next
  have l : count s.next i t < s.next.U := count_lt _ _ (by omega)
  rw [f,← Nat.mod_eq_of_lt l]
  rcases ready with h|h
  · rw [h,zero_add]
  exact (phased b d.period h).1

end Seed

end
end Gacs.Paper.Uniform.Live.Desk.Wave

