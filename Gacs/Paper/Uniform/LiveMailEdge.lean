module

public import Gacs.Paper.Uniform.LiveMailRoot

/-! §18.1. The peer lookup on a physical tiling. The
same equations cover the two directions, the seam and
all interior addresses. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Nine Twelve Thirteen Seventeen Template Frontier Access
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t : ℕ}

open Mail

def link (s : Level) (u : Ten.Input Card) (j : Bool) :=
  edge s u.center.here (u.side j).here j (u.adjacent j)

def Seed.node (v : Literal p m) (d : Seed s) (x : ℤ) (t : ℕ) (k : Bool) (i : ℤ) :=
  d.port v x t (Mail.place s.next k i)

namespace Seed
variable (a : t ≤ 132*s.next.process) (r : Turn.seat s.next x = 0)
    {k : Bool} (b : within s.next i)
include a r b

theorem nodeHere (k : Bool) :
    let h := (d.node v x t k i).center.here
    h.addr = Mail.place s.next k i ∧ h.age = count s.next (Mail.place s.next k i) (d.base+t) % s.next.U ∧
      h.live = true ∧ h.member = true ∧ h.germ = false ∧ h.doomed = false :=
  front a r (onto _ _ b)

omit r b in
private theorem neighborPort {z j : ℤ} {m : Bool}
    (e : x+i+sign m = z+j) : (d.port v x t i).side m = (d.port v z t j).center := by
  rw [portSide a]
  unfold port site
  rw [← add_assoc,e]

theorem joint {z j : ℤ} (o : Turn.seat s.next z = 0) (c : within s.next j) (l : Bool)
    (e : x+Mail.place s.next k i+sign l = z+Mail.place s.next k j) :
    (d.node v x t k i).side l = (d.node v z t k j).center ∧
    link s.next (d.node v x t k i) l =
    if Mail.place s.next k j = Mail.place s.next k i+dir l then .same
    else if Mail.place s.next k i = endAddr s.next l ∧
        Mail.place s.next k j = endAddr s.next (!l) then .touching
    else if 0 ≤ (Mail.place s.next k i-endAddr s.next l)*dir l ∧
      0 ≤ (Mail.place s.next k j-endAddr s.next (!l))*dir (!l) ∧
      (Mail.place s.next k i = endAddr s.next l ∨ Mail.place s.next k j = endAddr s.next (!l))
      then .extended else .absent := by
  have p : (d.node v x t k i).side l = (d.node v z t k j).center := neighborPort a e
  have h₁ := nodeHere (d:=d) (v:=v) a r b k
  have h₂ := nodeHere (d:=d) (v:=v) a o c k
  have c₁ : (d.node v x t k i).adjacent l = true := adjacent a _ _ _
  refine ⟨p,?_⟩
  rw [link,c₁,p,edge]
  cases l <;> simp [h₁.1,h₂.1,h₁.2.2.1,h₂.2.2.1,dir,sub_eq_zero] <;> simp only [eq_comm]

theorem plus (k : Bool) (e : i+1 < s.next.Q) :
    (d.node v x t k i).side k = (d.node v x t k (i+1)).center ∧
      link s.next (d.node v x t k i) k = .same := by
  have y : within s.next (i+1) := ⟨by have := b.1; omega,e⟩
  obtain ⟨u,f⟩ := joint (k:=k) (d:=d) (v:=v) a r b r y k
    (by rw [Mail.sweep,← add_assoc]; rfl)
  exact ⟨u,f.trans (ite_eq_left (Mail.sweep _ _ _))⟩

theorem minus (k : Bool) (e : 0 < i) :
    (d.node v x t k i).side (!k) = (d.node v x t k (i-1)).center ∧
      link s.next (d.node v x t k i) (!k) = .same := by
  have y : within s.next (i-1) := ⟨by omega,by have := b.2;omega⟩
  have h : Mail.place s.next k (i-1) = Mail.place s.next k i + dir (!k) := by
    cases k <;> simp [Mail.place,dir] <;> omega
  obtain ⟨u,f⟩ := joint (k:=k) (d:=d) (v:=v) a r b r y (!k)
    (by rw [h,← add_assoc]; rfl)
  exact ⟨u,f.trans (ite_eq_left h)⟩

end Seed

end
end Gacs.Paper.Uniform.Live.Desk.Wave

