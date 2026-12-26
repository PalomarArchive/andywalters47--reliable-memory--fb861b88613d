module

public import Gacs.Paper.Uniform.LiveDrainBase

/-! §18.1. At every full row the pre-update old ports are the exact adjacent physical racks. This also covers the two monitoring calls at the seam while the clocks are on opposite sides of Finish. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.Drainage
open Nine Twelve Thirteen Seventeen Template Frontier Access Mail
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t T : ℕ} {k l : Bool} {f : Field}

variable (clock : Turn.rowAt d.paint (Turn.Powered.controls (d.line v t)) t) (r : Turn.seat s.next x = 0)
    (b : within s.next i)
include clock r b

theorem nodeHere (k : Bool) :
    let h := (d.node v x t k i).center.here
    h.addr = Mail.place s.next k i ∧ h.age = count s.next (Mail.place s.next k i) t % s.next.U ∧
      h.live = true ∧ h.member = true ∧ h.germ = false ∧ h.doomed = false :=
  front clock r (onto _ _ b)

omit r b in
private theorem neighborPort {z j : ℤ} {m : Bool}
    (e : x+i+sign m = z+j) : (d.port v x t i).side m = (d.port v z t j).center := by
  rw [portSide clock]
  unfold Seed.port Seed.site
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
  have p : (d.node v x t k i).side l = (d.node v z t k j).center := neighborPort clock e
  have h₁ := nodeHere (d:=d) (v:=v) clock r b k
  have h₂ := nodeHere (d:=d) (v:=v) clock o c k
  have c₁ : (d.node v x t k i).adjacent l = true := adjacent clock _ _ _
  refine ⟨p,?_⟩
  rw [link,c₁,p,edge]
  cases l <;> simp [h₁.1,h₂.1,h₁.2.2.1,h₂.2.2.1,dir,sub_eq_zero] <;> simp only [eq_comm]

theorem plus (k : Bool) (e : i+1 < s.next.Q) :
    (d.node v x t k i).side k = (d.node v x t k (i+1)).center ∧
      link s.next (d.node v x t k i) k = .same := by
  have y : within s.next (i+1) := ⟨by have := b.1; omega,e⟩
  obtain ⟨u,f⟩ := joint (k:=k) (d:=d) (v:=v) clock r b r y k
    (by rw [Mail.sweep,← add_assoc]; rfl)
  exact ⟨u,f.trans (ite_eq_left (Mail.sweep _ _ _))⟩

theorem minus (k : Bool) (e : 0 < i) :
    (d.node v x t k i).side (!k) = (d.node v x t k (i-1)).center ∧
      link s.next (d.node v x t k i) (!k) = .same := by
  have y : within s.next (i-1) := ⟨by omega,by have := b.2;omega⟩
  have h : Mail.place s.next k (i-1) = Mail.place s.next k i + dir (!k) := by
    cases k <;> simp [Mail.place,dir] <;> omega
  obtain ⟨u,f⟩ := joint (k:=k) (d:=d) (v:=v) clock r b r y (!k)
    (by rw [h,← add_assoc]; rfl)
  exact ⟨u,f.trans (ite_eq_left h)⟩


theorem outer (k : Bool) (endAt : i+1 = s.next.Q) :
    (d.node v x t k i).side k = (d.node v (peer s.next x k) t k 0).center ∧
      link s.next (d.node v x t k i) k = .touching := by
  have l := (stages s.next).1
  have y : within s.next 0 := ⟨le_rfl,by omega⟩
  obtain ⟨u,f⟩ := joint (k:=k) (d:=d) (v:=v) clock r b (peer_root r k) y k
    (by cases k <;> simp [peer,Mail.place,dir,sign] <;> omega)
  have diff : Mail.place s.next k 0 ≠ Mail.place s.next k i+dir k := by
    cases k <;> simp [Mail.place,dir] <;> omega
  exact ⟨u,f.trans ((ite_eq_right diff).trans (ite_eq_left
    ⟨(Mail.leading _ _ _).mpr (by omega),(trailing _ _ _).mpr rfl⟩))⟩

theorem inner (k : Bool) (start : i=0) :
    (d.node v x t k i).side (!k) =
        (d.node v (peer s.next x (!k)) t k (s.next.Q-1)).center ∧
      link s.next (d.node v x t k i) (!k) = .touching := by
  have l := (stages s.next).1
  have y : within s.next ((s.next.Q:ℤ)-1) := by unfold Mail.within; omega
  obtain ⟨u,f⟩ := joint (k:=k) (d:=d) (v:=v) clock r b (peer_root r (!k)) y (!k)
    (by cases k <;> simp [peer,Mail.place,dir,sign] <;> omega)
  have diff : Mail.place s.next k ((s.next.Q:ℤ)-1) ≠ Mail.place s.next k i+dir (!k) := by
    cases k <;> simp [Mail.place,dir] <;> omega
  exact ⟨u,f.trans ((ite_eq_right diff).trans (ite_eq_left
    ⟨(trailing _ _ _).mpr start, by rw [Bool.not_not]; exact (Mail.leading _ _ _).mpr rfl⟩))⟩



end
end Gacs.Paper.Uniform.Live.Desk.Wave.Drainage

