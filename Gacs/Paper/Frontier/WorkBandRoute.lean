module

public import Gacs.Paper.Frontier.WorkBandPrior

/-! §19.5. The allocated transfer slot covers the two-age loss and
one-age gain at every leftward read in a full body. No bound on
relative elapsed wall time, except the actual dwell axioms, enters. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


def sendAge (s : Level) (r : Fin 3) := Wave.origin s r + Desk.begin s

def stageAge (s : Level) (r : Fin 3) (a : Geometry) (k : ℕ) :=
  sendAge s r + a.middle k

def wedge (s : Level) (r : Fin 3) (a : Geometry) (k d v : ℕ) :=
  stageAge s r a k ≤ v + 2*d ∧ v ≤ stageAge s r a k + d

variable {a : Geometry} {d z : ℕ}

theorem travel (room : 400000000 ≤ s.plan.R) (time : a.duration ≤ s.Q)
    (h : k < 3*a.word) (range : d ≤ a.hops k) (site : wedge s r a k d z) :
    s.compute + 2 ≤ z ∧ sendAge s r ≤ z ∧ z < resetAge s r ∧
    (z-sendAge s r) / a.slot = k := by
  have l := interval s r room
  have q := (stages s).1
  have o : s.compute ≤ Wave.origin s r := Nat.le_add_right _ _
  have first : s.compute + 2 ≤ sendAge s r := by unfold sendAge Desk.begin;omega
  have last : sendAge s r + a.duration ≤ resetAge s r := by
    unfold sendAge resetAge Desk.begin;omega
  have pos : 0 < a.slot := by unfold Geometry.slot Geometry.reach;omega
  have nearest := a.distance k h
  have band : sendAge s r + k*a.slot ≤ z ∧ z < sendAge s r + (k+1)*a.slot := by
    rw [Nat.succ_mul]
    unfold wedge stageAge Geometry.middle at site
    simp only [show a.slot = 6*a.reach from rfl] at site ⊢
    omega
  have inside : (k+1)*a.slot ≤ a.duration := Nat.mul_le_mul_right _ h
  have lower : sendAge s r ≤ z := le_self_add.trans band.1
  refine ⟨first.trans lower,lower,by omega,?_⟩
  exact Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr (by rw [Nat.succ_eq_add_one]; omega)))
    ((Nat.le_div_iff_mul_le pos).mpr (by omega))

theorem toLeft (site : wedge s r a k d z) {z' : ℕ}
    (slip : z ≤ z'+2) (close : z' ≤ z+1) :
    wedge s r a k (d+1) z' := by unfold wedge at *; omega

theorem relative (h : sendAge (P.lev n) r ≤ z) (room : 400000000 ≤ (P.lev n).plan.R)
    (last : z ≤ resetAge (P.lev n) r) {x : (P.floor n).S}
    (e : reading P n x = z) :
    localTime P n x = z - sendAge (P.lev n) r := by
  have l := interval _ r room
  have low : Wave.origin (P.lev n) r ≤ z := le_self_add.trans h
  have high : z < Wave.origin (P.lev n) r + Eval.span (P.lev n) :=
    last.trans_lt (lt_of_le_of_lt le_self_add l.2.1)
  rw [localTime,e,Past.atTick _ _ _ low high,Nat.sub_sub]
  rfl

theorem cost (eq : Equipped P v) (n : ℕ) (arg : Ten.Input (P.floor (n+1)).S) :
    (geometry P n).reach < (P.lev n).Q ∧ (geometry P n).duration ≤ (P.lev n).Q := by
  rw [sizeOfInput eq.rule arg]
  exact ⟨(eq.job n arg).side,(eq.job n arg).post⟩

namespace Pass
variable {B : Prop} (g : Pass j o lo hi pivot r B)
include g
variable (fee : launchRoom j o lo r)
include fee

theorem written (eq : Equipped D.toTower v) (arg : Ten.Input j.U.S)
    (on : i < j.s.Q) (inside : u ∈ Set.Icc lo hi) (out : t ∈ Set.Icc lo hi)
    (low : sendAge j.s r ≤ heightAt j o i u) (high : heightAt j o i u ≤ resetAge j.s r)
    (call : Gap15.producedAt j.A (point j o i) u t) :
    let y := j.h (point j o i) u
    ∃ l : Bool, (0 < i → l = (cable D.toTower j.n (j.h (point j o (i-1)) u)).1) ∧
      cable D.toTower j.n (j.h (point j o i) t) = (geometry D.toTower j.n).move i
        (heightAt j o i u - sendAge j.s r) (socket D.toTower j.n y l) := by
  have m := g.passage.identified on out
  have hi₀ : heightAt j o i lo + 7 ≤ heightAt j o i u := by
    have high' := fee i on
    have unit := (interval j.s r g.passage.room).2.2.2
    unfold threshold at high'
    unfold sendAge Desk.begin at low
    omega
  obtain ⟨l,y,h⟩ := move (q:=portsAt j o i u) eq call (g.passage.identified on inside)
    (m.1.trans_ne (by decide)) (g.passage.registers on inside.1 inside.2 hi₀) arg
  refine ⟨l,?_,?_⟩
  · intro pos
    have near : Gap15.near j.A (point j o i) false = point j o (i-1) := by
      have z := (j.pitch_next o (i-1)).2
      rwa [Nat.sub_add_cancel pos] at z
    obtain ⟨side,live⟩ := g.port on (by omega : i-1 < j.s.Q) inside near
    exact (y live).trans (congrArg (fun z => (cable D.toTower j.n z).1) side)
  rw [relative (P:=D.toTower) (n:=j.n) low g.passage.room high (x:=(portsAt j o i u).center) rfl] at h
  exact h

end Pass
end
end Gacs.Paper.Frontier.WorkBand
