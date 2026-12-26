module

public import Gacs.Paper.Uniform.LiveRandomDate
public import Gacs.Paper.Uniform.LiveMailWords

/-! §19.7. The first cell's actual pulse is an old local bit.
A repeated call at that age sees the drawn flag and cannot
redraw. The observation is made before the random encoding. -/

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

namespace Draw
variable {root : Turn.seat s.next x = 0}


def raw (v : Literal p m) (d : Seed s) (x : ℤ) (t : ℕ) :=
  (current (d.site v x t 0).blur).rand

def state (v : Literal p m) (d : Seed s) (x : ℤ) (t : ℕ) : Bool × Bool :=
  ((d.memo v x t 0).drawn,(d.memo v x t 0).retained)

def sampleAt (v : Literal p m) (d : Seed s) (x : ℤ) := raw v d x (first p s.next)

private theorem localStep (z : Sample) (p : Plan) (k : Access.cut z.blur = false) :
    let n := (p.call z.blur).effect.mail
    (n.drawn,n.retained) =
      Live.sample ⟨z.s,(current z.blur).head.addr,p.setup⟩ (current z.blur) := by
  rw [Access.reply,k]
  rfl

variable (fund : Funded v (task y)) (seat : Turn.seat s.next x = 0)
include fund seat
set_option maxHeartbeats 1000000 in
theorem stageStep (lo : Wave.origin s.next 2 ≤ Wave.count s.next 0 t)
    (hi : Wave.count s.next 0 t < endAge p s.next) (time : t ≤ 132*s.next.process) :
    let k := Wave.count s.next 0 t
    state v d x (t+1) =
      if k < Wave.origin s.next 2 + Eval.unit s.next then (false,false)
      else if k = pulse p s.next ∧ (state v d x t).1 = false ∧ first p s.next ≤ t then (true,raw v d x t)
      else state v d x t := by
  let z := d.site v x t 0
  have c := d.initial v time (Wave.warm (i:=0) (by unfold Wave.origin at lo;omega))
  have a : Wave.inside s.next 0 := ⟨by decide,by have := (stages s.next).1;omega⟩
  have e := funded fund
  have l := tailRoom e
  have u := (Wave.room s.next 2).1
  have g := stages s.next
  have age : (current z.blur).head.age = Wave.count s.next 0 t :=
    (Seed.located c seat a).2.trans (Nat.mod_eq_of_lt (by omega))
  have addr : (current z.blur).head.addr = 0 := (Seed.located c seat a).1
  have member : (current z.blur).head.member = true := by
    change decide (z.data.center.2.1.kind = .member) = true
    exact decide_eq_true (Seed.member c x 0)
  have cut : Access.cut z.blur = false := by
    rw [Access.cut,decide_eq_false_iff_not]
    intro bad
    have late : (current z.blur).head.age = s.next.U-1 := bad.1.1
    omega
  have w := Seed.returned c x 0 fund
  have pair : state v d x (t+1) =
      Live.sample ⟨s.next,(current z.blur).head.addr,p.setup⟩ (current z.blur) :=
    (Prod.ext w.drawn w.retained).trans (localStep z p cut)
  obtain ⟨comp,round,tick,unit⟩ := stage e lo hi
  have small : Wave.count s.next 0 t - Wave.origin s.next 2 < Eval.unit s.next ↔
      Wave.count s.next 0 t < Wave.origin s.next 2 + Eval.unit s.next := by omega
  have now : Wave.count s.next 0 t - Wave.origin s.next 2 =
      3*Eval.unit s.next+1+length p s.next ↔ Wave.count s.next 0 t = pulse p s.next := by
    unfold pulse;omega
  have he : (⟨s.next,0,p.setup⟩ : Visit).code = length p s.next := rfl
  have gate : (3*Eval.unit s.next+1 < Wave.count s.next 0 t - Wave.origin s.next 2 ∧
      Wave.count s.next 0 t = pulse p s.next) ↔ Wave.count s.next 0 t = pulse p s.next := by
    have z₁ := len p s.next
    unfold pulse;omega
  have phase : (current z.blur).marchCount = Turn.owed (Turn.dist s.next 0) t := by
    have q := c (x+0)
    rw [Seed.position seat a] at q
    exact q.phase
  have ready (h : Wave.count s.next 0 t = pulse p s.next) :
      Turn.owed (Turn.dist s.next 0) t ≤ 130 ↔ first p s.next ≤ t := by
    have pay := len p s.next
    unfold first Wave.date Wave.skew
    unfold Wave.count Wave.skew at h
    unfold pulse at h ⊢
    unfold Turn.owed
    split_ifs <;> omega
  rw [pair,Live.sample,addr,member,age,phase]
  simp only [Clock.tail,comp,round,tick,unit,he,Bool.not_true,show ((0:ℤ) != 0) = false by decide,beq_self_eq_true,
    Bool.false_or,Bool.true_and,Bool.false_eq_true,ite_false,decide_eq_true_eq,small,
    Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',now,gate]
  by_cases on : Wave.count s.next 0 t = pulse p s.next
  · simp only [ready on]
    rfl
  simp only [on,false_and,ite_false]
  rfl

end Draw

end
end Gacs.Paper.Uniform.Live.Systematic
