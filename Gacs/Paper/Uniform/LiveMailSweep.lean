module

public import Gacs.Paper.Uniform.LiveMailRelease
public import Gacs.Paper.Uniform.LiveSealPlan
public import Gacs.Paper.Uniform.LiveFenceMail
public import Gacs.Paper.Uniform.LiveMailPorts

/-! §18.3. Each site of the word line executes the sweep.
Its local equation follows from the visible triple and
nothing has been supplied to the rule as a delivery oracle. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Twelve Seventeen Template Access Mail
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t : ℕ}

namespace Sweep
variable {k : Bool} {f : Field} {r : ℕ} (w : Sweep v d x k f r t)
    (a : r*Mail.period s.next+t < 132*s.next.process)
    (root : Turn.seat s.next x = 0) (l : t < Mail.period s.next)
    (b : within s.next i)
include a root l w b

theorem left (cold : d.base = 0) :
    Posting s.next k f (d.node v x (r*Mail.period s.next+t) k i)
      (d.cargo v x k f r) t i := by
  have n := Seed.nodeHere (v:=v) (d:=d) a.le root b k
  have pos := n.1
  have y : (d.node v x (r*Mail.period s.next+t) k i).center.here.age < s.next.growing := by
    rw [n.2.1,cold,zero_add, Nat.mod_eq_of_lt (count_lt _ _ (by have := stages s.next;omega))]
    have e := stages s.next
    unfold count
    omega
  refine ⟨⟨b,pos,n.2.2.2.1,y⟩,l,w.sent _ b,?_,?_,?_,?_,?_⟩
  · by_cases e : i = 0
    · obtain ⟨_,h⟩ := Seed.inner (v:=v) (d:=d) a.le root b k e
      rw [noBack h,stream,ite_eq_right (by omega)]
    have c : within s.next (i-1) := by have := b.1; have := b.2; unfold within; omega
    obtain ⟨near,h⟩ := Seed.minus (v:=v) (d:=d) a.le root b k (by have := b.1;omega)
    rw [inbound h,near,w.sent _ c]
  · intro allowed
    by_cases e : i+1 < s.next.Q
    · obtain ⟨near,h⟩ := Seed.plus (v:=v) (d:=d) a.le root b k e
      rw [outbound h,near,w.sent _ ⟨by have := b.1;omega,e⟩]
    have u : i+1 = s.next.Q := by have := b.2;omega
    obtain ⟨near,h⟩ := Seed.outer (v:=v) (d:=d) a.le root b k u
    have z : within s.next 0 := by unfold within;have := b.1;omega
    rw [acrossEdge h,near,w.received _ z,u,atZero _ _ _ _ t (by omega) l]
  · by_cases e : i+1 = s.next.Q
    · rw [ite_eq_left e]
      exact (Seed.outer a.le root b k e).2
    rw [ite_eq_right e]
    exact (Seed.plus a.le root b k (by have := b.2;omega)).2
  · intro on beginAt
    have z : within s.next 0 := by unfold within;have := b.1;omega
    obtain ⟨near,h⟩ := Seed.outer (v:=v) (d:=d) a.le root b k on
    refine ⟨d.older v x k f r,?_⟩
    rw [acrossEdge h,near,w.received _ z,landed,ite_eq_left (by omega)]
  intro e
  have eq : shot s.next r i = r*Mail.period s.next+t := by
    have := b.1
    unfold shot; omega
  rw [mark,Seed.cargo,eq]
  unfold Live.issued
  rw [pos]

theorem right :
    Receiving s.next k f (d.node v (peer s.next x k) (r*Mail.period s.next+t) k i)
      (d.older v x k f r) (d.cargo v x k f r) t i := by
  have root' := peer_root root k
  have n := Seed.nodeHere (v:=v) (d:=d) a.le root' b k
  refine ⟨b,n.1,l,w.received _ b,?_,?_,?_⟩
  · by_cases e : i = 0
    · obtain ⟨near,h⟩ := Seed.inner (v:=v) (d:=d) a.le root' b k e
      have z : within s.next ((s.next.Q:ℤ)-1) := by unfold within;have := b.2;omega
      rw [crossing h,near,reverse_peer,w.sent _ z,atMinus _ _ _ _ _ l,e]
      rfl
    have c : within s.next (i-1) := by have := b.1; have := b.2; unfold within; omega
    obtain ⟨near,h⟩ := Seed.minus (v:=v) (d:=d) a.le root' b k (by have := b.1;omega)
    rw [inbound h,near,w.received _ c]
  · split
    next e =>
      obtain ⟨near,h⟩ := Seed.plus (v:=v) (d:=d) a.le root' b k e
      rw [outbound h,near,w.received _ ⟨by have := b.1;omega,e⟩]
    next e =>
      have y : i+1 = s.next.Q := by have := b.2; omega
      exact noFurther (Seed.outer a.le root' b k y).2
  intro e
  exact (Seed.plus a.le root' b k e).2

end Sweep

end
end Gacs.Paper.Uniform.Live.Desk.Wave
